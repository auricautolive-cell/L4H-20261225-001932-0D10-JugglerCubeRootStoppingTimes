import Juggler.Descent

namespace Juggler.Block252

private theorem checked1 : oddBlock 11 2064385 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2066433 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2068481 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2070529 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2064385 ≤ i) (hi : i < 2072577) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2068481
  ·
    by_cases cut1_2 : i < 2066433
    ·
      exact oddBlockSound 11 2064385 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2066433 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2070529
    ·
      exact oddBlockSound 11 2068481 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2070529 checked4 i (by omega) (by omega)

end Juggler.Block252
