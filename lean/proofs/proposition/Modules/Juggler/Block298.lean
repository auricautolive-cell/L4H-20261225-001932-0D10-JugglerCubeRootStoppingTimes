import Juggler.Descent

namespace Juggler.Block298

private theorem checked1 : oddBlock 11 2441217 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2443265 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2445313 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2447361 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2441217 ≤ i) (hi : i < 2449409) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2445313
  ·
    by_cases cut1_2 : i < 2443265
    ·
      exact oddBlockSound 11 2441217 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2443265 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2447361
    ·
      exact oddBlockSound 11 2445313 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2447361 checked4 i (by omega) (by omega)

end Juggler.Block298
