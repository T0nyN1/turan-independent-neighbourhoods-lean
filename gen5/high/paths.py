# Folders.  The Lean files go to PowersFive/High, or to the folder in the environment variable HIGH_OUT (for a comparison without changing anything)
import os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(os.environ.get('HIGH_OUT') or os.path.join(HERE, '..', '..', 'PowersFive', 'High'), '')
