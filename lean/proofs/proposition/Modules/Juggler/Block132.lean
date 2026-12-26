import Juggler.Descent

namespace Juggler.Block132

private theorem checked1 : oddBlock 11 1081345 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1083393 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1085441 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1087489 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1081345 ≤ i) (hi : i < 1089537) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1085441
  ·
    by_cases cut1_2 : i < 1083393
    ·
      exact oddBlockSound 11 1081345 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1083393 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1087489
    ·
      exact oddBlockSound 11 1085441 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1087489 checked4 i (by omega) (by omega)

end Juggler.Block132
