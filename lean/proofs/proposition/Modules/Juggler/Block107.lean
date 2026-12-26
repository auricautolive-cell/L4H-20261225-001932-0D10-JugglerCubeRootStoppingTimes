import Juggler.Descent

namespace Juggler.Block107

private theorem checked1 : oddBlock 11 876545 = true := by decide +kernel
private theorem checked2 : oddBlock 11 878593 = true := by decide +kernel
private theorem checked3 : oddBlock 11 880641 = true := by decide +kernel
private theorem checked4 : oddBlock 11 882689 = true := by decide +kernel

theorem covered (i : Nat) (lo : 876545 ≤ i) (hi : i < 884737) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 880641
  ·
    by_cases cut1_2 : i < 878593
    ·
      exact oddBlockSound 11 876545 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 878593 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 882689
    ·
      exact oddBlockSound 11 880641 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 882689 checked4 i (by omega) (by omega)

end Juggler.Block107
