import P1
import P2
/-! Two contributions that each compile alone, both declaring `helper`.
Expected: ERROR on the import line, "environment already contains 'helper' from P1". -/
def linked := fillA + fillB
