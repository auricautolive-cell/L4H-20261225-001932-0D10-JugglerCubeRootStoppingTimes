import Juggler.Descent

namespace Juggler.Block397

private theorem checked1 : oddBlock 11 3252225 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3254273 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3256321 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3258369 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3252225 ≤ i) (hi : i < 3260417) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3256321
  ·
    by_cases cut1_2 : i < 3254273
    ·
      exact oddBlockSound 11 3252225 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3254273 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3258369
    ·
      exact oddBlockSound 11 3256321 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3258369 checked4 i (by omega) (by omega)

end Juggler.Block397
