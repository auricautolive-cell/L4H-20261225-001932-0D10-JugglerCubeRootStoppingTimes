import Juggler.Descent

namespace Juggler.Block014

private theorem checked1 : oddBlock 11 114689 = true := by decide +kernel
private theorem checked2 : oddBlock 11 116737 = true := by decide +kernel
private theorem checked3 : oddBlock 11 118785 = true := by decide +kernel
private theorem checked4 : oddBlock 11 120833 = true := by decide +kernel

theorem covered (i : Nat) (lo : 114689 ≤ i) (hi : i < 122881) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 118785
  ·
    by_cases cut1_2 : i < 116737
    ·
      exact oddBlockSound 11 114689 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 116737 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 120833
    ·
      exact oddBlockSound 11 118785 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 120833 checked4 i (by omega) (by omega)

end Juggler.Block014
