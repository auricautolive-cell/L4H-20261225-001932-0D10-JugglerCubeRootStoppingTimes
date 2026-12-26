import Juggler.Descent

namespace Juggler.Block398

private theorem checked1 : oddBlock 11 3260417 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3262465 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3264513 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3266561 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3260417 ≤ i) (hi : i < 3268609) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3264513
  ·
    by_cases cut1_2 : i < 3262465
    ·
      exact oddBlockSound 11 3260417 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3262465 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3266561
    ·
      exact oddBlockSound 11 3264513 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3266561 checked4 i (by omega) (by omega)

end Juggler.Block398
