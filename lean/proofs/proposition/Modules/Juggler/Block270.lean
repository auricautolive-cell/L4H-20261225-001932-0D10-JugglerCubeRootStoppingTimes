import Juggler.Descent

namespace Juggler.Block270

private theorem checked1 : oddBlock 11 2211841 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2213889 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2215937 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2217985 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2211841 ≤ i) (hi : i < 2220033) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2215937
  ·
    by_cases cut1_2 : i < 2213889
    ·
      exact oddBlockSound 11 2211841 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2213889 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2217985
    ·
      exact oddBlockSound 11 2215937 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2217985 checked4 i (by omega) (by omega)

end Juggler.Block270
