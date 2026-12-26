import Juggler.Descent

namespace Juggler.Block431

private theorem checked1 : oddBlock 11 3530753 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3532801 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3534849 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3536897 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3530753 ≤ i) (hi : i < 3538945) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3534849
  ·
    by_cases cut1_2 : i < 3532801
    ·
      exact oddBlockSound 11 3530753 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3532801 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3536897
    ·
      exact oddBlockSound 11 3534849 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3536897 checked4 i (by omega) (by omega)

end Juggler.Block431
