import Target

open scoped BigOperators

private abbrev Row := Fin 4 → Fin 3

private def adjacent (a b : Row) : Prop :=
  ∀ j : Fin 3,
    let w : ℤ := (a j.castSucc).val
    let x : ℤ := (a j.succ).val
    let y : ℤ := (b j.castSucc).val
    let z : ℤ := (b j.succ).val
    [x - w, z - x, y - z, w - y].Pairwise (· ≠ ·)

private instance (a b : Row) : Decidable (adjacent a b) := by
  unfold adjacent
  infer_instance

private def validPath (n : ℕ) (p : Fin (n + 1) → Row) : Prop :=
  ∀ i : Fin n, adjacent (p i.castSucc) (p i.succ)

private abbrev Paths (n : ℕ) := {p : Fin (n + 1) → Row // validPath n p}
private abbrev Ending (n : ℕ) (a : Row) :=
  {p : Fin (n + 1) → Row // validPath n p ∧ p (Fin.last n) = a}

private noncomputable def endCount (n : ℕ) (a : Row) : ℕ := Nat.card (Ending n a)

private theorem prefix_valid (n : ℕ) (p : Fin (n + 2) → Row) (hp : validPath (n + 1) p) :
    validPath n (fun i => p i.castSucc) := by
  intro i
  exact hp i.castSucc

private theorem snoc_valid (n : ℕ) (p : Fin (n + 1) → Row) {t : Row}
    (hp : validPath n p) (ha : adjacent (p (Fin.last n)) t) :
    validPath (n + 1) (Fin.snoc p t) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [Fin.succ_last] using ha
  · simpa [← Fin.castSucc_succ] using hp j

private abbrev Before (n : ℕ) (r : Row) :=
  {p : Paths n // adjacent (p.val (Fin.last n)) r}

private def deleteLastEquiv (n : ℕ) (r : Row) : Ending (n + 1) r ≃ Before n r where
  toFun p :=
    ⟨⟨(fun i => p.val i.castSucc), prefix_valid n p.val p.property.1⟩, by
      have h := p.property.1 (Fin.last n)
      simpa [Fin.succ_last, p.property.2] using h⟩
  invFun q :=
    ⟨Fin.snoc q.val.val r, snoc_valid n q.val.val q.val.property q.property,
      Fin.snoc_last _ _⟩
  left_inv p := by
    apply Subtype.ext
    funext j
    change @Fin.snoc (n + 1) (fun _ => Row) (fun i => p.val i.castSucc) r j = p.val j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      exact p.property.2.symm
    · rw [Fin.snoc_castSucc]
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change @Fin.snoc (n + 1) (fun _ => Row) q.val.val r i.castSucc = q.val.val i
    rw [Fin.snoc_castSucc]

private def beforeEquiv (n : ℕ) (r : Row) :
    (Σ a : {a : Row // adjacent a r}, Ending n a.val) ≃ Before n r :=
  (Equiv.sigmaCongrRight (fun _a =>
    { toFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
      invFun := fun p => ⟨p.val.val, p.val.property, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })).trans
  (Equiv.sigmaSubtypeFiberEquivSubtype (fun p : Paths n => p.val (Fin.last n)) (fun _ => Iff.rfl))

private def endingEquiv (n : ℕ) (r : Row) :
    Ending (n + 1) r ≃ (Σ a : {a : Row // adjacent a r}, Ending n a.val) :=
  (deleteLastEquiv n r).trans (beforeEquiv n r).symm

private def pathEndEquiv (n : ℕ) : Paths n ≃ (Σ a : Row, Ending n a) where
  toFun p := ⟨p.val (Fin.last n), ⟨p.val, p.property, rfl⟩⟩
  invFun q := ⟨q.2.val, q.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a, ⟨p, hp, hpa⟩⟩
    subst a
    rfl

private theorem allCount (n : ℕ) : Nat.card (Paths n) = ∑ a : Row, endCount n a := by
  rw [Nat.card_congr (pathEndEquiv n), Nat.card_sigma]
  rfl

private theorem endCount_succ (n : ℕ) (r : Row) :
    endCount (n + 1) r = ∑ a : {a : Row // adjacent a r}, endCount n a.val := by
  unfold endCount
  rw [Nat.card_congr (endingEquiv n r), Nat.card_sigma]

private theorem endCount_zero (r : Row) : endCount 0 r = 1 := by
  let e : Ending 0 r ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => r, by
        exact ⟨fun i => Fin.elim0 i, rfl⟩⟩
      left_inv := by
        intro p
        apply Subtype.ext
        funext i
        rw [show i = Fin.last 0 by apply Fin.ext; omega]
        exact p.property.2.symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp)

private def rowClass (r : Row) : Fin 4 :=
  if r ∈ ([![0, 2, 0, 2], ![2, 0, 2, 0]] : List Row) then 1
  else if r ∈ ([![0, 1, 0, 1], ![1, 2, 1, 2], ![1, 0, 1, 0], ![2, 1, 2, 1]] : List Row) then 2
  else if r ∈ ([![0, 1, 0, 2], ![2, 0, 2, 1], ![0, 2, 0, 1], ![2, 1, 2, 0],
    ![0, 2, 1, 2], ![1, 0, 2, 0], ![1, 2, 0, 2], ![2, 0, 1, 0]] : List Row) then 3
  else 0

private def predecessorCount (r : Row) (c : Fin 4) : ℕ :=
  ((Finset.univ : Finset Row).filter (fun a => adjacent a r ∧ rowClass a = c)).card

private def transition (target source : Fin 4) : ℕ :=
  if target = 1 ∧ source = 2 then 2
  else if (target = 2 ∧ source = 1) ∨ (target = 3 ∧ source = 3) then 1 else 0

private theorem transition_certificate :
    ∀ (r : Row) (c : Fin 4), predecessorCount r c = transition (rowClass r) c := by
  decide +kernel

private theorem row_counts :
    ∀ c : Fin 4, ((Finset.univ : Finset Row).filter (fun a => rowClass a = c)).card =
      (![67, 2, 4, 8] : Fin 4 → ℕ) c := by decide +kernel

private theorem transition_sum (r : Row) (weights : Fin 4 → ℕ) :
    (∑ a : {a : Row // adjacent a r}, weights (rowClass a.val)) =
      ∑ c : Fin 4, transition (rowClass r) c * weights c := by
  change (∑ a : {a : Row // adjacent a r}, (weights ∘ rowClass) a.val) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun a => adjacent a r)) (by simp)
    (weights ∘ rowClass), ← Finset.sum_fiberwise _ rowClass]
  apply Finset.sum_congr rfl
  intro c _
  rw [← transition_certificate r c]
  have heq (a : Row)
      (ha : a ∈ ((Finset.univ.filter (fun p => adjacent p r)).filter (fun p => rowClass p = c))) :
      (weights ∘ rowClass) a = weights c :=
    congrArg weights (Finset.mem_filter.mp ha).2
  rw [show (∑ a ∈ (Finset.univ.filter (fun p => adjacent p r)).filter (fun p => rowClass p = c),
    (weights ∘ rowClass) a) = ∑ _a ∈ (Finset.univ.filter (fun p => adjacent p r)).filter
      (fun p => rowClass p = c), weights c from Finset.sum_congr rfl heq,
    Finset.sum_const, nsmul_eq_mul]
  simp only [predecessorCount, Finset.filter_filter, Nat.cast_id]

private def weights (n : ℕ) : Fin 4 → ℕ :=
  ![if n = 0 then 1 else 0, 2 ^ ((n + 1) / 2), 2 ^ (n / 2), 1]

private theorem weights_succ (n : ℕ) (c : Fin 4) :
    (∑ k : Fin 4, transition c k * weights n k) = weights (n + 1) c := by
  fin_cases c <;> simp [transition, weights]
  rw [show (n + 1 + 1) / 2 = n / 2 + 1 by omega, pow_succ]
  ring

private theorem endCount_formula (n : ℕ) (r : Row) : endCount n r = weights n (rowClass r) := by
  induction n generalizing r with
  | zero =>
    rw [endCount_zero]
    generalize rowClass r = c
    fin_cases c <;> decide
  | succ n ih =>
    rw [endCount_succ]
    simp_rw [ih]
    rw [transition_sum, weights_succ]

private theorem path_count (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Paths n) = 2 * 2 ^ ((n + 1) / 2) + 4 * 2 ^ (n / 2) + 8 := by
  rw [allCount]
  simp_rw [endCount_formula]
  change ∑ a ∈ (Finset.univ : Finset Row), (weights n ∘ rowClass) a = _
  rw [← Finset.sum_fiberwise _ rowClass]
  have hf (c : Fin 4) :
      (∑ a ∈ (Finset.univ : Finset Row) with rowClass a = c, (weights n ∘ rowClass) a) =
        (![67, 2, 4, 8] : Fin 4 → ℕ) c * weights n c := by
    calc
      _ = ∑ _a ∈ (Finset.univ : Finset Row) with rowClass _a = c, weights n c := by
        apply Finset.sum_congr rfl
        intro a ha
        exact congrArg (weights n) (Finset.mem_filter.mp ha).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, row_counts, Nat.cast_id]
  simp_rw [hf]
  simp [Fin.sum_univ_four, weights, show n ≠ 0 by omega]

private theorem closed_form (n : ℕ) :
    (2 * (2 : ℝ) ^ ((n + 1) / 2 : ℕ) + 4 * (2 : ℝ) ^ (n / 2 : ℕ) + 8) / 4 =
      Real.rpow 2 ((n : ℝ) / 2 - 2) *
        ((2 * Real.sqrt 2 - 3) * (-1 : ℝ) ^ (n + 1) + 3 + 2 * Real.sqrt 2) + 2 := by
  change _ = (2 : ℝ) ^ ((n : ℝ) / 2 - 2) *
    ((2 * Real.sqrt 2 - 3) * (-1 : ℝ) ^ (n + 1) + 3 + 2 * Real.sqrt 2) + 2
  let q := n / 2
  have hpos : (0 : ℝ) < 2 := by norm_num
  by_cases hmod : n % 2 = 0
  · have hn : n = 2 * q := by dsimp [q]; omega
    have hq : (n + 1) / 2 = q := by dsimp [q]; omega
    have hs : (-1 : ℝ) ^ (n + 1) = -1 := by
      rw [show n + 1 = 2 * q + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hexp : (n : ℝ) / 2 - 2 = (q : ℝ) + (-2) := by rw [hn]; push_cast; ring
    rw [hq, hs, hexp, Real.rpow_add hpos, Real.rpow_natCast, Real.rpow_neg_ofNat]
    change (2 * (2 : ℝ) ^ q + 4 * (2 : ℝ) ^ q + 8) / 4 = _
    norm_num
    ring
  · have hn : n = 2 * q + 1 := by dsimp [q]; omega
    have hq : (n + 1) / 2 = q + 1 := by dsimp [q]; omega
    have hs : (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [show n + 1 = 2 * (q + 1) by omega, pow_mul]
      norm_num
    have hexp : (n : ℝ) / 2 - 2 = ((q : ℝ) - 2) + 1 / 2 := by rw [hn]; push_cast; ring
    rw [hq, hs, hexp, Real.rpow_add hpos, Real.rpow_sub hpos, Real.rpow_natCast,
      Real.rpow_ofNat, ← Real.sqrt_eq_rpow, pow_succ]
    change (2 * ((2 : ℝ) ^ q * 2) + 4 * (2 : ℝ) ^ q + 8) / 4 = _
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [congrArg (fun x => (2 : ℝ) ^ q * x) hsqrt]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  change (Nat.card (Paths n) : ℝ) / 4 = _
  rw [path_count n hn]
  push_cast
  exact closed_form n
