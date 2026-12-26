import Juggler.Descent

namespace Juggler.Block194

private theorem checked1 : oddBlock 11 1589249 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1591297 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1593345 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1595393 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1589249 ≤ i) (hi : i < 1597441) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1593345
  ·
    by_cases cut1_2 : i < 1591297
    ·
      exact oddBlockSound 11 1589249 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1591297 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1595393
    ·
      exact oddBlockSound 11 1593345 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1595393 checked4 i (by omega) (by omega)

end Juggler.Block194
