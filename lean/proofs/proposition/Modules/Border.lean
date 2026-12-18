import Mathlib

namespace Barry

open Polynomial Matrix

/-- The first n columns multiply by a² − bX. The last column holds p. -/
noncomputable def border (a b : ℤ) (n : ℕ) (p : ℤ[X]) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i j =>
  if j.val = n then p.coeff i.val else
    (if j.val = i.val then a^2 else 0) - (if j.val+1 = i.val then b else 0)

theorem border_update (a b : ℤ) (n : ℕ) (p : ℤ[X]) :
    border a b n p = (border a b n 0).updateCol (Fin.last n) (fun i => p.coeff i.val) := by
  ext i j
  by_cases h : j = Fin.last n
  · subst j
    simp [border]
  · have h' : j.val ≠ n := fun e => h (Fin.ext e)
    simp [border, h, h']

theorem border_add (a b : ℤ) (n : ℕ) (p q : ℤ[X]) :
    (border a b n (p + q)).det = (border a b n p).det + (border a b n q).det := by
  rw [border_update _ _ _ (p + q), border_update _ _ _ p, border_update _ _ _ q,
    ← det_updateCol_add]
  simp [Pi.add_def]

theorem border_scale (a b : ℤ) (n : ℕ) (c : ℤ) (p : ℤ[X]) :
    (border a b n (C c * p)).det = c * (border a b n p).det := by
  rw [border_update _ _ _ (C c * p), border_update _ _ _ p, ← det_updateCol_smul]
  simp [Pi.smul_def]

theorem border_X (a b : ℤ) (n : ℕ) (p : ℤ[X]) :
    (border a b (n+1) (X * p)).det = a^2 * (border a b n p).det := by
  rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n+1+1))]
  · have h : (border a b (n+1) (X * p)).submatrix Fin.succ Fin.succ = border a b n p := by
      ext i j
      simp [border, coeff_X_mul]
    rw [Fin.succAbove_zero, h]
    simp [border]
  · intro j _ hj
    have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
    simp [border, h]
  · simp

theorem border_shift (a b : ℤ) (n : ℕ) (p : ℤ[X]) (hp : p.coeff (n+1) = 0) :
    (border a b (n+1) p).det = b * (border a b n p).det := by
  let j₀ := (Fin.last n).castSucc
  rw [det_succ_row _ (Fin.last (n+1)), Finset.sum_eq_single j₀]
  · have h : (border a b (n+1) p).submatrix Fin.castSucc j₀.succAbove = border a b n p := by
      ext i j
      by_cases hj : j.val = n
      · have e : j = Fin.last n := Fin.ext hj
        subst j
        simp [j₀, border, Fin.succAbove]
      · have hj' : j.castSucc < j₀ := by change j.val < n; omega
        simp [border, Fin.succAbove_of_castSucc_lt _ _ hj', hj, Nat.ne_of_lt j.isLt]
    rw [Fin.succAbove_last, h]
    have es : (-1:ℤ)^((n+1)+n) = -1 := by
      rw [show n+1+n = 2*n+1 by omega, pow_succ, pow_mul]
      norm_num
    simp [j₀, border, es]
  · intro j _ hj
    have h : j.val ≠ n := fun e => hj (Fin.ext e)
    by_cases h₁ : j.val = n+1 <;> simp [border, hp, h, h₁]
  · simp

end Barry
