import Juggler.Descent

namespace Juggler.Block309

private theorem checked1 : oddBlock 11 2531329 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2533377 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2535425 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2537473 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2531329 ≤ i) (hi : i < 2539521) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2535425
  ·
    by_cases cut1_2 : i < 2533377
    ·
      exact oddBlockSound 11 2531329 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2533377 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2537473
    ·
      exact oddBlockSound 11 2535425 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2537473 checked4 i (by omega) (by omega)

end Juggler.Block309
