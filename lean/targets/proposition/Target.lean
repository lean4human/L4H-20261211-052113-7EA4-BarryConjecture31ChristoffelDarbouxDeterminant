import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (a b : ℤ),
    let g : PowerSeries ℤ :=
      PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1
    let f : PowerSeries ℤ :=
      PowerSeries.X * (1 + PowerSeries.C b * PowerSeries.X) * g ^ 2
    let rowPolynomial (r : ℕ) : Polynomial ℤ :=
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (PowerSeries.coeff r (g * f ^ k)) * Polynomial.X ^ k
    let numerator : Polynomial (Polynomial ℤ) :=
      (rowPolynomial (n + 1)).map Polynomial.C * Polynomial.C (rowPolynomial n) -
        (rowPolynomial n).map Polynomial.C * Polynomial.C (rowPolynomial (n + 1))
    let matrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun i j =>
      ∑ s ∈ Finset.range (min (n - i.val) j.val + 1),
        (numerator.coeff (i.val + 1 + s)).coeff (j.val - s)
    Matrix.det matrix =
      a ^ (Nat.choose (n + 1) 2) * (a + b) ^ n * (a + 2 * b) ^ (Nat.choose n 2)
