import Juggler.Descent

namespace Juggler.Block026

private theorem checked1 : oddBlock 11 212993 = true := by decide +kernel
private theorem checked2 : oddBlock 11 215041 = true := by decide +kernel
private theorem checked3 : oddBlock 11 217089 = true := by decide +kernel
private theorem checked4 : oddBlock 11 219137 = true := by decide +kernel

theorem covered (i : Nat) (lo : 212993 ≤ i) (hi : i < 221185) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 217089
  ·
    by_cases cut1_2 : i < 215041
    ·
      exact oddBlockSound 11 212993 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 215041 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 219137
    ·
      exact oddBlockSound 11 217089 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 219137 checked4 i (by omega) (by omega)

end Juggler.Block026
