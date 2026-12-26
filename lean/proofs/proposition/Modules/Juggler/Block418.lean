import Juggler.Descent

namespace Juggler.Block418

private theorem checked1 : oddBlock 11 3424257 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3426305 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3428353 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3430401 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3424257 ≤ i) (hi : i < 3432449) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3428353
  ·
    by_cases cut1_2 : i < 3426305
    ·
      exact oddBlockSound 11 3424257 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3426305 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3430401
    ·
      exact oddBlockSound 11 3428353 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3430401 checked4 i (by omega) (by omega)

end Juggler.Block418
