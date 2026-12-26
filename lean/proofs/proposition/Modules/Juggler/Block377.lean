import Juggler.Descent

namespace Juggler.Block377

private theorem checked1 : oddBlock 11 3088385 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3090433 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3092481 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3094529 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3088385 ≤ i) (hi : i < 3096577) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3092481
  ·
    by_cases cut1_2 : i < 3090433
    ·
      exact oddBlockSound 11 3088385 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3090433 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3094529
    ·
      exact oddBlockSound 11 3092481 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3094529 checked4 i (by omega) (by omega)

end Juggler.Block377
