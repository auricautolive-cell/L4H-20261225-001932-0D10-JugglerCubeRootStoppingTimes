import Juggler.Descent

namespace Juggler.Block250

private theorem checked1 : oddBlock 11 2048001 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2050049 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2052097 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2054145 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2048001 ≤ i) (hi : i < 2056193) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2052097
  ·
    by_cases cut1_2 : i < 2050049
    ·
      exact oddBlockSound 11 2048001 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2050049 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2054145
    ·
      exact oddBlockSound 11 2052097 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2054145 checked4 i (by omega) (by omega)

end Juggler.Block250
