import Juggler.Descent

namespace Juggler.Block131

private theorem checked1 : oddBlock 11 1073153 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1075201 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1077249 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1079297 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1073153 ≤ i) (hi : i < 1081345) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1077249
  ·
    by_cases cut1_2 : i < 1075201
    ·
      exact oddBlockSound 11 1073153 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1075201 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1079297
    ·
      exact oddBlockSound 11 1077249 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1079297 checked4 i (by omega) (by omega)

end Juggler.Block131
