import Juggler.Descent

namespace Juggler.Block210

private theorem checked1 : oddBlock 11 1720321 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1722369 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1724417 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1726465 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1720321 ≤ i) (hi : i < 1728513) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1724417
  ·
    by_cases cut1_2 : i < 1722369
    ·
      exact oddBlockSound 11 1720321 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1722369 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1726465
    ·
      exact oddBlockSound 11 1724417 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1726465 checked4 i (by omega) (by omega)

end Juggler.Block210
