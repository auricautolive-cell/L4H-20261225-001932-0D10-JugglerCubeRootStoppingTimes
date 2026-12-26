import Juggler.Descent

namespace Juggler.Block346

private theorem checked1 : oddBlock 11 2834433 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2836481 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2838529 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2840577 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2834433 ≤ i) (hi : i < 2842625) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2838529
  ·
    by_cases cut1_2 : i < 2836481
    ·
      exact oddBlockSound 11 2834433 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2836481 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2840577
    ·
      exact oddBlockSound 11 2838529 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2840577 checked4 i (by omega) (by omega)

end Juggler.Block346
