import Juggler.Descent

namespace Juggler.Block408

private theorem checked1 : oddBlock 11 3342337 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3344385 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3346433 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3348481 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3342337 ≤ i) (hi : i < 3350529) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3346433
  ·
    by_cases cut1_2 : i < 3344385
    ·
      exact oddBlockSound 11 3342337 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3344385 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3348481
    ·
      exact oddBlockSound 11 3346433 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3348481 checked4 i (by omega) (by omega)

end Juggler.Block408
