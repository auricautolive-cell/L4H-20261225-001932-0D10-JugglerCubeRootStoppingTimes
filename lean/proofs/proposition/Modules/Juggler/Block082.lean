import Juggler.Descent

namespace Juggler.Block082

private theorem checked1 : oddBlock 11 671745 = true := by decide +kernel
private theorem checked2 : oddBlock 11 673793 = true := by decide +kernel
private theorem checked3 : oddBlock 11 675841 = true := by decide +kernel
private theorem checked4 : oddBlock 11 677889 = true := by decide +kernel

theorem covered (i : Nat) (lo : 671745 ≤ i) (hi : i < 679937) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 675841
  ·
    by_cases cut1_2 : i < 673793
    ·
      exact oddBlockSound 11 671745 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 673793 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 677889
    ·
      exact oddBlockSound 11 675841 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 677889 checked4 i (by omega) (by omega)

end Juggler.Block082
