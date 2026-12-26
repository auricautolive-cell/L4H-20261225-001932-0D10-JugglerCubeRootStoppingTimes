import Juggler.Descent

namespace Juggler.Block242

private theorem checked1 : oddBlock 11 1982465 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1984513 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1986561 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1988609 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1982465 ≤ i) (hi : i < 1990657) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1986561
  ·
    by_cases cut1_2 : i < 1984513
    ·
      exact oddBlockSound 11 1982465 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1984513 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1988609
    ·
      exact oddBlockSound 11 1986561 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1988609 checked4 i (by omega) (by omega)

end Juggler.Block242
