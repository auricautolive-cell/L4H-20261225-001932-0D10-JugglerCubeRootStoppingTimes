import Juggler.Descent

namespace Juggler.Block350

private theorem checked1 : oddBlock 11 2867201 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2869249 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2871297 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2873345 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2867201 ≤ i) (hi : i < 2875393) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2871297
  ·
    by_cases cut1_2 : i < 2869249
    ·
      exact oddBlockSound 11 2867201 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2869249 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2873345
    ·
      exact oddBlockSound 11 2871297 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2873345 checked4 i (by omega) (by omega)

end Juggler.Block350
