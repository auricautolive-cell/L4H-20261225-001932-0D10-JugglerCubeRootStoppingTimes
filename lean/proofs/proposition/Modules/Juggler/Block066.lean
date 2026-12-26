import Juggler.Descent

namespace Juggler.Block066

private theorem checked1 : oddBlock 11 540673 = true := by decide +kernel
private theorem checked2 : oddBlock 11 542721 = true := by decide +kernel
private theorem checked3 : oddBlock 11 544769 = true := by decide +kernel
private theorem checked4 : oddBlock 11 546817 = true := by decide +kernel

theorem covered (i : Nat) (lo : 540673 ≤ i) (hi : i < 548865) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 544769
  ·
    by_cases cut1_2 : i < 542721
    ·
      exact oddBlockSound 11 540673 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 542721 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 546817
    ·
      exact oddBlockSound 11 544769 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 546817 checked4 i (by omega) (by omega)

end Juggler.Block066
