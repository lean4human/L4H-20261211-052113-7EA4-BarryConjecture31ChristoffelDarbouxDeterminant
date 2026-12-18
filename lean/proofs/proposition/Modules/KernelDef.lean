import Rows

namespace Barry

open Polynomial

noncomputable def kernel (a b : ℤ) : ℕ → Polynomial (Polynomial ℤ)
  | 0 => 1
  | n+1 =>
    (row a b (n+1)).map C * C (row a b (n+1) + C b * row a b n) +
      (C (C (a^2)) - C (C b) * X) * kernel a b n

noncomputable def entry (a b : ℤ) (n i j : ℕ) : ℤ :=
  ((kernel a b n).coeff i).coeff j

end Barry
