import Teorema3964NormaParcial

namespace MILO.T4

theorem motor1_identidad_norma_compuesta {K N t w u v : ℤ}
    (nw : t ^ 2 + w ^ 2 = K ^ 2) (nn : u ^ 2 + v ^ 2 = N ^ 2) :
    (t * u - w * v) ^ 2 + (w * u + t * v) ^ 2 = (K * N) ^ 2 := by
  linear_combination (u ^ 2 + v ^ 2) * nw + K ^ 2 * nn

theorem motor2_testigo_5_13 :
    NormaDos 5 13 3 4 3 4 (4 * (-33) + 3 * 56) (5 * (4 * 5 + 3 * 12)) := by
  unfold NormaDos; decide

theorem motor3_simetria_signo_w {K N t w x y u v R I U V : ℤ}
    (hx : x = t * u - w * v) (hy : y = w * u + t * v)
    (nw : t ^ 2 + w ^ 2 = K ^ 2) (nn : u ^ 2 + v ^ 2 = N ^ 2) (eq : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2) :
    NormaDos K N t (-w) U V (I * x + R * y) (K * (I * u + R * v)) := by
  have h := normaParcial hx hy nw nn eq
  unfold NormaDos at *; simpa using h

theorem teorema_maestro_3964 {K N t w x y u v R I U V : ℤ}
    (hx : x = t * u - w * v) (hy : y = w * u + t * v)
    (nw : t ^ 2 + w ^ 2 = K ^ 2) (nn : u ^ 2 + v ^ 2 = N ^ 2) (eq : R ^ 2 + I ^ 2 = U ^ 2 + V ^ 2) :
    NormaDos K N t w U V (I * x + R * y) (K * (I * u + R * v)) :=
  normaParcial hx hy nw nn eq

#print axioms normaParcial
#print axioms motor1_identidad_norma_compuesta
#print axioms motor2_testigo_5_13
#print axioms motor3_simetria_signo_w
#print axioms teorema_maestro_3964

end MILO.T4
