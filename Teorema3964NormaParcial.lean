import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MILO.T4

def NormaDos (K N t w U V C D : ℤ) : Prop :=
  K * (C ^ 2 + D ^ 2) - 2 * t * C * D = K * N ^ 2 * w ^ 2 * (U ^ 2 + V ^ 2)

/-- Teorema #3964 (`normaParcial`, `FORMAL_N3/Posiciones8569.lean`, L156--L161):
Identidad bilineal exacta de norma entre la potencia completa `(x, y)` y la residual alineada `(u, v)`. -/
theorem normaParcial {K N t w x y u v R I U V : ℤ}
    (hx : x = t * u - w * v) (hy : y = w * u + t * v)
    (nw : t ^ 2 + w ^ 2 = K ^ 2) (nn : u ^ 2 + v ^ 2 = N ^ 2) (eq : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2) :
    NormaDos K N t w U V (I * x + R * y) (K * (I * u + R * v)) := by
  unfold NormaDos
  rw [hx, hy, ← nn, ← eq]
  linear_combination -K * (I * u + R * v) ^ 2 * nw

end MILO.T4
