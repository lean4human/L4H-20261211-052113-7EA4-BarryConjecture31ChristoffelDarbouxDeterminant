import KernelDef

namespace Barry

open PowerSeries in
theorem row_high (a b : ℤ) (n k : ℕ) (h : n < k) : (row a b n).coeff k = 0 := by
  have he : col a b k = X ^ k * (base a * ((1 + C b * X) * base a ^ 2) ^ k) := by
    unfold col
    rw [mul_assoc X, mul_pow X, mul_left_comm]
  rw [row_coeff, he, coeff_X_pow_mul', ite_eq_right (by omega)]

open PowerSeries in
theorem row_top (a b : ℤ) (n : ℕ) : (row a b n).coeff n = 1 := by
  have he : col a b n = X ^ n * (base a * ((1 + C b * X) * base a ^ 2) ^ n) := by
    unfold col
    rw [mul_assoc X, mul_pow X, mul_left_comm]
  have h0 := base_coeff a 0
  rw [coeff_zero_eq_constantCoeff, pow_zero] at h0
  rw [row_coeff, he, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff]
  simp [h0]

open Polynomial

theorem entry_high (a b : ℤ) (n i j : ℕ) (h : n < i ∨ n < j) :
    entry a b n i j = 0 := by
  unfold entry
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [kernel, coeff_one, Nat.ne_of_gt (show 0 < j by omega)]
    | succ i => simp [kernel, coeff_one]
  | succ n ih =>
    rw [kernel, sub_mul, mul_assoc (C (C b))]
    have hrow : (row a b (n+1)).coeff i *
        ((row a b (n+1)).coeff j + b * (row a b n).coeff j) = 0 := by
      rcases h with hi | hj
      · rw [row_high a b _ _ hi, zero_mul]
      · rw [row_high a b _ _ hj, row_high a b n j (by omega)]
        ring
    have hi := ih i (by omega)
    cases i with
    | zero =>
      simp only [coeff_add, coeff_mul_C, coeff_map, coeff_C_mul, coeff_sub,
        coeff_X_mul_zero, coeff_zero, hrow, hi]
      ring
    | succ i =>
      have hi' := ih i (by omega)
      simp only [coeff_add, coeff_mul_C, coeff_map, coeff_C_mul, coeff_sub,
        coeff_X_mul, hrow, hi, hi']
      ring

end Barry
