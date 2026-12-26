import Juggler.Descent

namespace Juggler.Block401

private theorem checked1 : oddBlock 11 3284993 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3287041 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3289089 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3291137 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3284993 ≤ i) (hi : i < 3293185) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3289089
  ·
    by_cases cut1_2 : i < 3287041
    ·
      exact oddBlockSound 11 3284993 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3287041 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3291137
    ·
      exact oddBlockSound 11 3289089 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3291137 checked4 i (by omega) (by omega)

end Juggler.Block401
