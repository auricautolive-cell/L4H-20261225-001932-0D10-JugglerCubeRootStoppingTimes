import Juggler.Descent

namespace Juggler.Block375

private theorem checked1 : oddBlock 11 3072001 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3074049 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3076097 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3078145 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3072001 ≤ i) (hi : i < 3080193) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3076097
  ·
    by_cases cut1_2 : i < 3074049
    ·
      exact oddBlockSound 11 3072001 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3074049 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3078145
    ·
      exact oddBlockSound 11 3076097 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3078145 checked4 i (by omega) (by omega)

end Juggler.Block375
