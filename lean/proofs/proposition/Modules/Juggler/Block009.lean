import Juggler.Descent

namespace Juggler.Block009

private theorem checked1 : oddBlock 11 73729 = true := by decide +kernel
private theorem checked2 : oddBlock 11 75777 = true := by decide +kernel
private theorem checked3 : oddBlock 11 77825 = true := by decide +kernel
private theorem checked4 : oddBlock 11 79873 = true := by decide +kernel

theorem covered (i : Nat) (lo : 73729 ≤ i) (hi : i < 81921) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 77825
  ·
    by_cases cut1_2 : i < 75777
    ·
      exact oddBlockSound 11 73729 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 75777 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 79873
    ·
      exact oddBlockSound 11 77825 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 79873 checked4 i (by omega) (by omega)

end Juggler.Block009
