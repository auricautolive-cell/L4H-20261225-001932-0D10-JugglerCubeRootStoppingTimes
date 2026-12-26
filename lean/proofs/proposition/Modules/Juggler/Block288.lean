import Juggler.Descent

namespace Juggler.Block288

private theorem checked1 : oddBlock 11 2359297 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2361345 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2363393 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2365441 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2359297 ≤ i) (hi : i < 2367489) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2363393
  ·
    by_cases cut1_2 : i < 2361345
    ·
      exact oddBlockSound 11 2359297 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2361345 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2365441
    ·
      exact oddBlockSound 11 2363393 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2365441 checked4 i (by omega) (by omega)

end Juggler.Block288
