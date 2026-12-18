import RowBounds

namespace Barry

open Polynomial

noncomputable def numer (a b : ℤ) (n : ℕ) : Polynomial (Polynomial ℤ) :=
  (row a b (n+1)).map C * C (row a b n) -
    (row a b n).map C * C (row a b (n+1))

theorem numer_eq (a b : ℤ) (n : ℕ) :
    numer a b n = (X - C X) * kernel a b n := by
  induction n with
  | zero =>
    rw [numer, kernel, show 0 + 1 = (1 : ℕ) by rfl, row_one, row_zero]
    simp only [Polynomial.map_add, map_X, map_C, map_add, Polynomial.map_one, map_one]
    ring
  | succ n ih =>
    rw [kernel, mul_add, mul_left_comm (X - C X) _ (kernel a b n), ← ih]
    unfold numer
    rw [row_step]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_C,
      map_X, map_sub, map_mul, map_add]
    ring

theorem numer_zero (a b : ℤ) (n i : ℕ) :
    ((numer a b n).coeff (i+1)).coeff 0 = entry a b n i 0 := by
  rw [numer_eq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_sub,
    coeff_X_mul_zero, sub_zero]
  rfl

theorem numer_step (a b : ℤ) (n i j : ℕ) :
    ((numer a b n).coeff (i+1)).coeff (j+1) =
      entry a b n i (j+1) - entry a b n (i+1) j := by
  rw [numer_eq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_sub, coeff_X_mul]
  rfl

theorem entry_sum (a b : ℤ) (n i j t : ℕ) (ht : t ≤ j)
    (stop : i+t = n ∨ t = j)
    (high : ∀ k, entry a b n (n+1) k = 0) :
    entry a b n i j =
      ∑ s ∈ Finset.range (t+1), ((numer a b n).coeff (i+1+s)).coeff (j-s) := by
  induction t generalizing i j with
  | zero =>
    rw [Finset.sum_range_one, Nat.add_zero, Nat.sub_zero]
    cases j with
    | zero => rw [numer_zero]
    | succ j =>
      have e : i = n := by omega
      rw [numer_step, e, high, sub_zero]
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero, numer_step]
      have e := ih (i+1) j (by omega) (by omega)
      rw [e]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.add_succ, Nat.succ_add]
      ring

theorem entry_formula (a b : ℤ) (n i j : ℕ) (hi : i ≤ n)
    (high : ∀ k, entry a b n (n+1) k = 0) :
    entry a b n i j =
      ∑ s ∈ Finset.range (min (n-i) j + 1),
        ((numer a b n).coeff (i+1+s)).coeff (j-s) := by
  exact entry_sum a b n i j _ (min_le_right _ _) (by omega) high

theorem entry_eq (a b : ℤ) (n i j : ℕ) (hi : i ≤ n) (_hj : j ≤ n) :
    entry a b n i j =
      ∑ s ∈ Finset.range (min (n-i) j + 1),
        ((((row a b (n+1)).map C * C (row a b n) -
          (row a b n).map C * C (row a b (n+1))).coeff (i+1+s))).coeff (j-s) := by
  exact entry_formula a b n i j hi (fun k => entry_high a b n (n+1) k (Or.inl (by omega)))

end Barry
