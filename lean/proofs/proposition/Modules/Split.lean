import Border
import RowBounds

namespace Barry

open Polynomial Matrix

noncomputable def gram (a b : ℤ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j => entry a b n i.val j.val

noncomputable def rightFactor (a b : ℤ) (n : ℕ) :
    Matrix (Fin (n+1+1)) (Fin (n+1+1)) ℤ := fun i j =>
  if i.val = n+1 then (row a b (n+1)).coeff j.val + b * (row a b n).coeff j.val
  else entry a b n i.val j.val

theorem det_rightFactor (a b : ℤ) (n : ℕ) :
    (rightFactor a b n).det = (gram a b n).det := by
  rw [det_succ_column _ (Fin.last (n+1)), Finset.sum_eq_single (Fin.last (n+1))]
  · have h : (rightFactor a b n).submatrix Fin.castSucc Fin.castSucc = gram a b n := by
      ext i j
      simp [rightFactor, gram, Nat.ne_of_lt i.isLt]
    rw [Fin.succAbove_last, h]
    have es : (-1:ℤ)^((n+1)+(n+1)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    simp [rightFactor, es, row_top, row_high a b n (n+1) (by omega)]
  · intro j _ hj
    have h : j.val ≠ n+1 := fun e => hj (Fin.ext e)
    simp [rightFactor, h, entry_high a b n j.val (n+1) (by omega)]
  · simp

theorem entry_step (a b : ℤ) (n i j : ℕ) :
    entry a b (n+1) i j =
      (row a b (n+1)).coeff i * ((row a b (n+1)).coeff j + b * (row a b n).coeff j) +
      (a^2 * entry a b n i j - if i = 0 then 0 else b * entry a b n (i-1) j) := by
  unfold entry
  rw [kernel, sub_mul, mul_assoc (C (C b))]
  cases i with
  | zero =>
    simp only [coeff_add, coeff_mul_C, coeff_map, coeff_C_mul, coeff_sub,
      coeff_X_mul_zero, coeff_zero, ite_true, mul_zero]
  | succ i =>
    simp only [coeff_add, coeff_mul_C, coeff_map, coeff_C_mul, coeff_sub,
      coeff_X_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

theorem diagSum (a b : ℤ) (n i j : ℕ) :
    (∑ k : Fin (n+1), (if k.val = i then a^2 else 0) * entry a b n k.val j) =
      a^2 * entry a b n i j := by
  by_cases h : i < n+1
  · rw [Finset.sum_eq_single_of_mem (⟨i,h⟩ : Fin (n+1)) (Finset.mem_univ _)]
    · simp
    · intro k _ hk
      have : k.val ≠ i := fun e => hk (Fin.ext e)
      simp [this]
  · rw [entry_high a b n i j (by omega), mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    simp [show k.val ≠ i by omega]

theorem subdiagSum (a b : ℤ) (n i j : ℕ) :
    (∑ k : Fin (n+1), (if k.val+1 = i then b else 0) * entry a b n k.val j) =
      if i = 0 then 0 else b * entry a b n (i-1) j := by
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : i < n+1
    · rw [Finset.sum_eq_single_of_mem (⟨i,h⟩ : Fin (n+1)) (Finset.mem_univ _)]
      · simp
      · intro k _ hk
        have : k.val ≠ i := fun e => hk (Fin.ext e)
        simp [this]
    · rw [entry_high a b n i j (by omega), mul_zero]
      apply Finset.sum_eq_zero
      intro k _
      simp [show k.val ≠ i by omega]

theorem gram_product (a b : ℤ) (n : ℕ) :
    gram a b (n+1) = border a b (n+1) (row a b (n+1)) * rightFactor a b n := by
  ext i j
  rw [gram, entry_step, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have h (k : Fin (n+1)) : k.val ≠ n+1 := Nat.ne_of_lt k.isLt
  simp only [border, rightFactor, Fin.val_castSucc, Fin.val_last, h, ↓reduceIte, sub_mul,
    Finset.sum_sub_distrib, diagSum, subdiagSum]
  ring

end Barry
