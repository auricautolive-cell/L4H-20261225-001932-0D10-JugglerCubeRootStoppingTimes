import Juggler.Descent

namespace Juggler.Block097

private theorem checked1 : oddBlock 11 794625 = true := by decide +kernel
private theorem checked2 : oddBlock 11 796673 = true := by decide +kernel
private theorem checked3 : oddBlock 11 798721 = true := by decide +kernel
private theorem checked4 : oddBlock 11 800769 = true := by decide +kernel

theorem covered (i : Nat) (lo : 794625 ≤ i) (hi : i < 802817) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 798721
  ·
    by_cases cut1_2 : i < 796673
    ·
      exact oddBlockSound 11 794625 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 796673 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 800769
    ·
      exact oddBlockSound 11 798721 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 800769 checked4 i (by omega) (by omega)

end Juggler.Block097
