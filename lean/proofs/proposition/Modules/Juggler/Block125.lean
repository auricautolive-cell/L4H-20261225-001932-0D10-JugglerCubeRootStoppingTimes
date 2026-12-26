import Juggler.Descent

namespace Juggler.Block125

private theorem checked1 : oddBlock 11 1024001 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1026049 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1028097 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1030145 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1024001 ≤ i) (hi : i < 1032193) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1028097
  ·
    by_cases cut1_2 : i < 1026049
    ·
      exact oddBlockSound 11 1024001 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1026049 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1030145
    ·
      exact oddBlockSound 11 1028097 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1030145 checked4 i (by omega) (by omega)

end Juggler.Block125
