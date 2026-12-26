import Juggler.Descent

namespace Juggler.Block040

private theorem checked1 : oddBlock 11 327681 = true := by decide +kernel
private theorem checked2 : oddBlock 11 329729 = true := by decide +kernel
private theorem checked3 : oddBlock 11 331777 = true := by decide +kernel
private theorem checked4 : oddBlock 11 333825 = true := by decide +kernel

theorem covered (i : Nat) (lo : 327681 ≤ i) (hi : i < 335873) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 331777
  ·
    by_cases cut1_2 : i < 329729
    ·
      exact oddBlockSound 11 327681 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 329729 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 333825
    ·
      exact oddBlockSound 11 331777 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 333825 checked4 i (by omega) (by omega)

end Juggler.Block040
