import Juggler.Descent

namespace Juggler.Block315

private theorem checked1 : oddBlock 11 2580481 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2582529 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2584577 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2586625 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2580481 ≤ i) (hi : i < 2588673) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2584577
  ·
    by_cases cut1_2 : i < 2582529
    ·
      exact oddBlockSound 11 2580481 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2582529 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2586625
    ·
      exact oddBlockSound 11 2584577 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2586625 checked4 i (by omega) (by omega)

end Juggler.Block315
