import Juggler.Descent

namespace Juggler.Block423

private theorem checked1 : oddBlock 11 3465217 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3467265 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3469313 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3471361 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3465217 ≤ i) (hi : i < 3473409) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3469313
  ·
    by_cases cut1_2 : i < 3467265
    ·
      exact oddBlockSound 11 3465217 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3467265 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3471361
    ·
      exact oddBlockSound 11 3469313 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3471361 checked4 i (by omega) (by omega)

end Juggler.Block423
