import Juggler.Descent

namespace Juggler.Block151

private theorem checked1 : oddBlock 11 1236993 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1239041 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1241089 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1243137 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1236993 ≤ i) (hi : i < 1245185) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1241089
  ·
    by_cases cut1_2 : i < 1239041
    ·
      exact oddBlockSound 11 1236993 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1239041 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1243137
    ·
      exact oddBlockSound 11 1241089 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1243137 checked4 i (by omega) (by omega)

end Juggler.Block151
