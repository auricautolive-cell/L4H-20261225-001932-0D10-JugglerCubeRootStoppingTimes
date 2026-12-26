import Juggler.Descent

namespace Juggler.Block045

private theorem checked1 : oddBlock 11 368641 = true := by decide +kernel
private theorem checked2 : oddBlock 11 370689 = true := by decide +kernel
private theorem checked3 : oddBlock 11 372737 = true := by decide +kernel
private theorem checked4 : oddBlock 11 374785 = true := by decide +kernel

theorem covered (i : Nat) (lo : 368641 ≤ i) (hi : i < 376833) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 372737
  ·
    by_cases cut1_2 : i < 370689
    ·
      exact oddBlockSound 11 368641 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 370689 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 374785
    ·
      exact oddBlockSound 11 372737 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 374785 checked4 i (by omega) (by omega)

end Juggler.Block045
