import Juggler.Descent

namespace Juggler.Block114

private theorem checked1 : oddBlock 11 933889 = true := by decide +kernel
private theorem checked2 : oddBlock 11 935937 = true := by decide +kernel
private theorem checked3 : oddBlock 11 937985 = true := by decide +kernel
private theorem checked4 : oddBlock 11 940033 = true := by decide +kernel

theorem covered (i : Nat) (lo : 933889 ≤ i) (hi : i < 942081) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 937985
  ·
    by_cases cut1_2 : i < 935937
    ·
      exact oddBlockSound 11 933889 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 935937 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 940033
    ·
      exact oddBlockSound 11 937985 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 940033 checked4 i (by omega) (by omega)

end Juggler.Block114
