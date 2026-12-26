import Juggler.Descent

namespace Juggler.Block076

private theorem checked1 : oddBlock 11 622593 = true := by decide +kernel
private theorem checked2 : oddBlock 11 624641 = true := by decide +kernel
private theorem checked3 : oddBlock 11 626689 = true := by decide +kernel
private theorem checked4 : oddBlock 11 628737 = true := by decide +kernel

theorem covered (i : Nat) (lo : 622593 ≤ i) (hi : i < 630785) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 626689
  ·
    by_cases cut1_2 : i < 624641
    ·
      exact oddBlockSound 11 622593 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 624641 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 628737
    ·
      exact oddBlockSound 11 626689 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 628737 checked4 i (by omega) (by omega)

end Juggler.Block076
