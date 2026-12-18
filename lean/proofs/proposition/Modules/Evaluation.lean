import Border
import RowBounds

namespace Barry

open Matrix Polynomial

theorem border_row (a b : ℤ) (n : ℕ) :
    (border a b (n+1) (row a b (n+1))).det =
      a^(n+1) * (a+b) * (a+2*b)^n := by
  induction n with
  | zero =>
    have e : (border a b 0 1).det = 1 := by simp [border]
    rw [row_one, show X + C a = X * (1 : ℤ[X]) + C a * 1 by simp,
      border_add, border_X, border_scale, border_shift _ _ 0 1 (by rw [coeff_one]; simp), e]
    ring
  | succ n ih =>
    have hp := row_high a b (n+1) (n+2) (by omega)
    have hq := row_high a b n (n+2) (by omega)
    have hc : (border a b (n+2) (C (a^2) * row a b n)).det =
        (border a b (n+2) (C b * (X * row a b n))).det := by
      rw [border_scale, border_scale, border_X, border_shift _ _ (n+1) _ hq]
      ring
    have ht : row a b (n+2) + C (a^2) * row a b n =
        X * row a b (n+1) + C (2*a) * row a b (n+1) + C b * (X * row a b n) := by
      rw [row_step]
      ring
    have e := congrArg (fun p => (border a b (n+2) p).det) ht
    rw [border_add, border_add _ _ _ (_ + _), border_add _ _ _ (X * _), hc,
      border_X, border_scale _ _ _ (2*a), border_shift _ _ (n+1) _ hp, ih] at e
    rw [add_right_cancel e]
    ring

end Barry
