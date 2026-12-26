import Juggler.Descent

namespace Juggler.Block372

private theorem checked1 : oddBlock 11 3047425 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3049473 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3051521 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3053569 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3047425 ≤ i) (hi : i < 3055617) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3051521
  ·
    by_cases cut1_2 : i < 3049473
    ·
      exact oddBlockSound 11 3047425 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3049473 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3053569
    ·
      exact oddBlockSound 11 3051521 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3053569 checked4 i (by omega) (by omega)

end Juggler.Block372
