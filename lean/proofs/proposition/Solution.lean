import Target
import Kernel
import Evaluation
import Split

open Barry Matrix

theorem Barry.det_gram (a b : ℤ) (n : ℕ) :
    (gram a b n).det =
      a ^ (Nat.choose (n + 1) 2) * (a + b) ^ n * (a + 2 * b) ^ (Nat.choose n 2) := by
  induction n with
  | zero =>
    simp [gram, entry, kernel, Nat.choose]
  | succ n ih =>
    rw [gram_product, det_mul, det_rightFactor, border_row, ih,
      Nat.choose_succ_succ (n+1) 1, Nat.choose_one_right, Nat.choose_succ_succ n 1,
      Nat.choose_one_right, pow_add, pow_add, pow_succ (a+b)]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n a b
  dsimp only
  rw [← det_gram a b n]
  apply congrArg Matrix.det
  ext i j
  exact (entry_eq a b n i.val j.val (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt)).symm
