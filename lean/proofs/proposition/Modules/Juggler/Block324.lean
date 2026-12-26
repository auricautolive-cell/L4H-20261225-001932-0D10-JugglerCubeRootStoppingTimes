import Juggler.Descent

namespace Juggler.Block324

private theorem checked1 : oddBlock 11 2654209 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2656257 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2658305 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2660353 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2654209 ≤ i) (hi : i < 2662401) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2658305
  ·
    by_cases cut1_2 : i < 2656257
    ·
      exact oddBlockSound 11 2654209 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2656257 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2660353
    ·
      exact oddBlockSound 11 2658305 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2660353 checked4 i (by omega) (by omega)

end Juggler.Block324
