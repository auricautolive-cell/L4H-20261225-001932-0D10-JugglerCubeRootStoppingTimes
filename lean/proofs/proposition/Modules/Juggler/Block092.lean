import Juggler.Descent

namespace Juggler.Block092

private theorem checked1 : oddBlock 11 753665 = true := by decide +kernel
private theorem checked2 : oddBlock 11 755713 = true := by decide +kernel
private theorem checked3 : oddBlock 11 757761 = true := by decide +kernel
private theorem checked4 : oddBlock 11 759809 = true := by decide +kernel

theorem covered (i : Nat) (lo : 753665 ≤ i) (hi : i < 761857) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 757761
  ·
    by_cases cut1_2 : i < 755713
    ·
      exact oddBlockSound 11 753665 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 755713 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 759809
    ·
      exact oddBlockSound 11 757761 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 759809 checked4 i (by omega) (by omega)

end Juggler.Block092
