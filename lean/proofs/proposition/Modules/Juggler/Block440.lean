import Juggler.Descent

namespace Juggler.Block440

private theorem checked1 : oddBlock 11 3604481 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3606529 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3608577 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3610625 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3604481 ≤ i) (hi : i < 3612673) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3608577
  ·
    by_cases cut1_2 : i < 3606529
    ·
      exact oddBlockSound 11 3604481 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3606529 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3610625
    ·
      exact oddBlockSound 11 3608577 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3610625 checked4 i (by omega) (by omega)

end Juggler.Block440
