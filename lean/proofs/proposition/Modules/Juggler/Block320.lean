import Juggler.Descent

namespace Juggler.Block320

private theorem checked1 : oddBlock 11 2621441 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2623489 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2625537 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2627585 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2621441 ≤ i) (hi : i < 2629633) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2625537
  ·
    by_cases cut1_2 : i < 2623489
    ·
      exact oddBlockSound 11 2621441 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2623489 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2627585
    ·
      exact oddBlockSound 11 2625537 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2627585 checked4 i (by omega) (by omega)

end Juggler.Block320
