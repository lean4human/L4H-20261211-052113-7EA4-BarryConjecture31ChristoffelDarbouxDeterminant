import Mathlib

namespace Barry

open PowerSeries

noncomputable def base (a : ℤ) : PowerSeries ℤ :=
  invOfUnit (1 - C a * X) 1

noncomputable def col (a b : ℤ) (k : ℕ) : PowerSeries ℤ :=
  base a * (X * (1 + C b * X) * base a ^ 2) ^ k

noncomputable def row (a b : ℤ) (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1), Polynomial.C (coeff r (col a b k)) * Polynomial.X ^ k

theorem row_coeff (a b : ℤ) (r k : ℕ) :
    (row a b r).coeff k = coeff r (col a b k) := by
  rw [row, Polynomial.finsetSum_coeff]
  by_cases h : k < r + 1
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [Finset.sum_eq_zero]
    · have he : col a b k = X ^ k * (base a * ((1 + C b * X) * base a ^ 2) ^ k) := by
        unfold col
        rw [mul_assoc X, mul_pow X, mul_left_comm]
      rw [he, coeff_X_pow_mul', ite_eq_right (by omega)]
    · intro j hj
      have hne : j ≠ k := by have := Finset.mem_range.mp hj; omega
      simp [Ne.symm hne]

theorem base_mul (a : ℤ) : (1 - C a * X) * base a = 1 :=
  mul_invOfUnit _ 1 (by simp)

theorem coeff_shift (p : PowerSeries ℤ) (n : ℕ) :
    coeff (n+1) (X * p) = coeff n p := by
  simp

theorem base_coeff (a : ℤ) (n : ℕ) : coeff n (base a) = a ^ n := by
  have e := base_mul a
  rw [sub_mul, one_mul, mul_assoc] at e
  induction n with
  | zero =>
    have h := congrArg (coeff 0) e
    simpa [coeff_zero_eq_constantCoeff] using h
  | succ n ih =>
    have h := congrArg (coeff (n+1)) e
    rw [map_sub, coeff_C_mul, coeff_shift, ih, coeff_one, ite_eq_right (by omega),
      sub_eq_zero] at h
    rw [h, pow_succ', mul_comm]

theorem row_zero (a b : ℤ) : row a b 0 = 1 := by
  have h0 := base_coeff a 0
  rw [coeff_zero_eq_constantCoeff, pow_zero] at h0
  simp [row, col, h0]

theorem row_one (a b : ℤ) : row a b 1 = Polynomial.X + Polynomial.C a := by
  have h : coeff 1 (col a b 1) = 1 := by
    have e : col a b 1 = X * ((1 + C b * X) * base a ^ 3) := by
      unfold col
      ring
    have h0 := base_coeff a 0
    rw [coeff_zero_eq_constantCoeff, pow_zero] at h0
    rw [e, coeff_shift _ 0, coeff_zero_eq_constantCoeff]
    simp [h0]
  rw [row, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h]
  simp [col, base_coeff, add_comm]

theorem col_eq (a b : ℤ) (k : ℕ) :
    col a b (k+1) - C (2*a) * (X * col a b (k+1)) +
      C (a^2) * (X * (X * col a b (k+1))) =
      X * col a b k + C b * (X * (X * col a b k)) := by
  calc
    _ = (1 - C a * X)^2 * col a b (k+1) := by
      rw [map_mul, map_ofNat, map_pow]
      ring
    _ = X * (1 + C b * X) * col a b k * ((1 - C a * X) * base a)^2 := by
      unfold col
      rw [pow_succ]
      ring
    _ = _ := by rw [base_mul]; ring

theorem row_step (a b : ℤ) (n : ℕ) :
    row a b (n+2) = (Polynomial.X + Polynomial.C (2*a)) * row a b (n+1) -
      (Polynomial.C (a^2) - Polynomial.C b * Polynomial.X) * row a b n := by
  rw [add_mul, sub_mul, mul_assoc (Polynomial.C b)]
  ext k
  cases k with
  | zero =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, row_coeff]
    simp only [col, pow_zero, mul_one, base_coeff, pow_succ]
    ring
  | succ k =>
    have h := congrArg (coeff (n+2)) (col_eq a b k)
    simp only [map_add, map_sub, coeff_C_mul, coeff_shift] at h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, row_coeff]
    linear_combination h

end Barry
