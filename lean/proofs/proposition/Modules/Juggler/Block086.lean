import Juggler.Descent

namespace Juggler.Block086

private theorem checked1 : oddBlock 11 704513 = true := by decide +kernel
private theorem checked2 : oddBlock 11 706561 = true := by decide +kernel
private theorem checked3 : oddBlock 11 708609 = true := by decide +kernel
private theorem checked4 : oddBlock 11 710657 = true := by decide +kernel

theorem covered (i : Nat) (lo : 704513 ≤ i) (hi : i < 712705) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 708609
  ·
    by_cases cut1_2 : i < 706561
    ·
      exact oddBlockSound 11 704513 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 706561 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 710657
    ·
      exact oddBlockSound 11 708609 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 710657 checked4 i (by omega) (by omega)

end Juggler.Block086
