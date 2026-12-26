import Juggler.Descent

namespace Juggler.Block034

private theorem checked1 : oddBlock 11 278529 = true := by decide +kernel
private theorem checked2 : oddBlock 11 280577 = true := by decide +kernel
private theorem checked3 : oddBlock 11 282625 = true := by decide +kernel
private theorem checked4 : oddBlock 11 284673 = true := by decide +kernel

theorem covered (i : Nat) (lo : 278529 ≤ i) (hi : i < 286721) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 282625
  ·
    by_cases cut1_2 : i < 280577
    ·
      exact oddBlockSound 11 278529 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 280577 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 284673
    ·
      exact oddBlockSound 11 282625 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 284673 checked4 i (by omega) (by omega)

end Juggler.Block034
