import Juggler.Descent

namespace Juggler.Block204

private theorem checked1 : oddBlock 11 1671169 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1673217 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1675265 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1677313 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1671169 ≤ i) (hi : i < 1679361) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1675265
  ·
    by_cases cut1_2 : i < 1673217
    ·
      exact oddBlockSound 11 1671169 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1673217 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1677313
    ·
      exact oddBlockSound 11 1675265 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1677313 checked4 i (by omega) (by omega)

end Juggler.Block204
