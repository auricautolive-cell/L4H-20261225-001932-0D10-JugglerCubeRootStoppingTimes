import Juggler.Descent

namespace Juggler.Block426

private theorem checked1 : oddBlock 11 3489793 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3491841 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3493889 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3495937 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3489793 ≤ i) (hi : i < 3497985) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3493889
  ·
    by_cases cut1_2 : i < 3491841
    ·
      exact oddBlockSound 11 3489793 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3491841 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3495937
    ·
      exact oddBlockSound 11 3493889 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3495937 checked4 i (by omega) (by omega)

end Juggler.Block426
