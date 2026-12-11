import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let valid (A : Matrix (Fin (n + 1)) (Fin 4) (Fin 3)) : Prop :=
      ∀ (i : Fin n) (j : Fin 3),
        let a : ℤ := (A i.castSucc j.castSucc).val
        let b : ℤ := (A i.castSucc j.succ).val
        let c : ℤ := (A i.succ j.castSucc).val
        let d : ℤ := (A i.succ j.succ).val
        [b - a, d - b, c - d, a - c].Pairwise (· ≠ ·)
    let count := Nat.card {A : Matrix (Fin (n + 1)) (Fin 4) (Fin 3) // valid A}
    (count : ℝ) / 4 =
      Real.rpow (2 : ℝ) ((n : ℝ) / 2 - 2) *
        ((2 * Real.sqrt 2 - 3) * (-1 : ℝ) ^ (n + 1) + 3 + 2 * Real.sqrt 2) + 2
