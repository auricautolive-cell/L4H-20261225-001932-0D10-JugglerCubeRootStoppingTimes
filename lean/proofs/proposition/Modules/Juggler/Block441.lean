import Juggler.Descent

namespace Juggler.Block441

private theorem checked1 : oddBlock 11 3612673 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3614721 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3616769 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3618817 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3612673 ≤ i) (hi : i < 3620865) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3616769
  ·
    by_cases cut1_2 : i < 3614721
    ·
      exact oddBlockSound 11 3612673 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3614721 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3618817
    ·
      exact oddBlockSound 11 3616769 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3618817 checked4 i (by omega) (by omega)

end Juggler.Block441
