import chess
import tkinter as tk
import multiprocessing as mp
from PIL import Image, ImageTk
import math
import time
import functools
import random

# PROGRAM CONSTANTS --------------------------------------------------------------------------------------------
TITLE_SIZE = ('Calibri', 60, 'bold')
HEADING_SIZE = ('Calibri', 40)
SUBHEADING_SIZE = ('Calibri', 20)
INFO_SIZE = ('Calibri', 14)

BG_COLOUR = '#0E0E18'
LABEL_COLOUR = "#073763"
BUTTON_COLOUR = "#1F7ED7"

# maximum depth of the minimax function for the chess AI
DEPTH_LIMIT = 4

# evaluation function data
mg_pawn_table = [
  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,
  12.25,  16.75,   7.625,  11.875,   8.5,  15.75,   4.25,  -1.375,
  -0.75,   0.875,   3.25,   3.875,   8.125,   7,   3.125,  -2.5,
  -1.75,   1.625,   0.75,   2.625,   2.875,   1.5,   2.125,  -2.875,
  -3.375,  -0.25,  -0.625,  1.5,  2.125,   0.75,   1.25,  -3.125,
  -3.25,  -0.5,  -0.5,  -1.75,  -1.75,   0.375,   4.125,  -1.5,
  -4.375,  -0.125,  -2.5,  -5,  -5,   3,   4.75,  -2.75,
  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,
]

eg_pawn_table = [
  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,
  22.25,  21.625,  19.75,  16.75,  18.375,  16.5,  20.625,  23.375,
  11.75,  12.5,  10.625,   8.375,   7,   6.625,  10.25,  10.5,
   4,   3,   1.625,   0.625,  -0.25,   0.5,   2.125,   2.125,
   1.625,   1.125,  -0.375,  -0.875,  -0.875,  -1,   0.375,  -0.125,
   0.5,   0.875,  -0.75,  -0.975,  -0.95,  -0.625,  -0.125,  -1,
   1.625,   1,   1,   1.25,   1.625,  0.0,   0.25,  -0.875,
  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,  0.0,
]

mg_knight_table = [
  -20.875,  -11.125,  -4.25,  -6.125,   7.625,  -12.125,  -1.875,  -13.375,
  -9.125,  -5.125,   9,   4.5,   2.875,   7.75,   0.875,  -2.125,
  -5.875,   7.5,   4.625,   8.125,  10.5,  16.125,   9.125,   5.5,
  -1.125,   2.125,   2.375,   6.625,   4.625,   8.625,   2.25,   2.75,
  -1.625,   0.5,   2,   1.625,   3.5,   2.375,   2.625,  -1,
  -2.875,  -1.125,   1.5,   1.25,   2.375,   2.125,   3.125,  -2,
  -3.625,  -6.625,  -1.5,  -0.375,  -0.125,   2.25,  -1.75,  -2.375,
  -13.125,  -2.625,  -7.25,  -4.125,  -2.125,  -3.5,  -2.375,  -2.875,
]

eg_knight_table = [
  -7.25,  -4.75,  -1.625,  -3.5,  -3.875,  -3.375,  -7.875,  -12.375,
  -3.125,  -1,  -3.125,  -0.25,  -1.125,  -3.125,  -3,  -6.5,
  -3,  -2.5,   1.25,   1.125,  -0.125,  -1.125,  -2.375,  -5.125,
  -2.125,   0.375,   2.75,   2.75,   2.75,   1.375,   1,  -2.25,
  -2.25,  -0.75,   2,   3.125,   2,   2.125,   0.5,  -2.25,
  -2.875,  -0.375,  -0.125,   1.875,   1.25,  -0.375,  -2.5,  -2.75,
  -5.25,  -2.5,  -1.25,  -0.625,  -0.25,  -2.5,  -2.875,  -5.5,
  -3.625,  -6.375,  -2.875,  -1.875,  -2.75,  -2.25,  -6.25,  -8,
]

mg_bishop_table = [
  -3.625,   0.5,  -10.25,  -4.625,  -3.125,  -5.25,   0.875,  -1,
  -3.25,   2,  -2.25,  -1.625,   3.75,   7.375,   2.25,  -5.875,
  -2,   4.625,   5.375,   5,   4.375,   6.25,   4.625,  -0.25,
  -0.5,   0.625,   2.375,   6.25,   4.625,   4.625,   0.875,  -0.25,
  -0.75,   1.625,   1.625,   3.25,   4.25,   1.5,   1.25,   0.5,
  0.0,   1.875,   1.875,   1.875,   1.75,   3.375,   2.25,   1.25,
   0.5,   1.875,   2,  0.0,   0.875,   2.625,   4.125,   0.125,
  -4.125,  -0.375,  -1.75,  -2.625,  -1.625,  -1.5,  -4.875,  -2.625,
]

eg_bishop_table = [
  -1.75,  -2.625,  -1.375,  -1,  -0.875,  -1.125,  -2.125,  -3,
  -1,  -0.5,   0.875,  -1.5,  -0.375,  -1.625,  -0.5,  -1.75,
   0.25,  -1,  0.0,  -0.125,  -0.25,   0.75,  0.0,   0.5,
  -0.375,   1.125,   1.5,   1.125,   1.75,   1.25,   0.375,   0.25,
  -0.75,   0.375,   1.625,   2.375,   0.875,   1.25,  -0.375,  -1.125,
  -1.5,  -0.375,   1,   1.25,   1.625,   0.375,  -0.875,  -1.875,
  -1.75,  -2.25,  -0.875,  -0.125,   0.5,  -1.125,  -1.875,  -3.375,
  -2.875,  -1.125,  -2.875,  -0.625,  -1.125,  -2,  -0.625,  -2.125,
]

mg_rook_table = [
   4,   5.25,   4,   6.375,   7.875,   1.125,   3.875,   5.375,
   3.375,   4,   7.25,   7.75,  10,   8.375,   3.25,   5.5,
  -0.625,   2.375,   3.25,   4.5,   2.125,   5.625,   7.625,   2,
  -3,  -1.375,   0.875,   3.25,   3,   4.375,  -1,  -2.5,
  -4.5,  -3.25,  -1.5,  -0.125,   1.125,  -0.875,   0.75,  -2.875,
  -5.625,  -3.125,  -2,  -2.125,   0.375,  0.0,  -0.625,  -4.125,
  -5.5,  -2,  -2.5,  -1.125,  -0.125,   1.375,  -0.75,  -8.875,
  -2.375,  -1.625,   0.125,   2.125,   2,   0.875,  -4.625,  -3.25,
]

eg_rook_table = [
   1.625,   1.25,   2.25,   1.875,   1.5,   1.5,   1,   0.625,
   1.375,   1.625,   1.625,   1.375,  -0.375,   0.375,   1,   0.375,
   0.875,   0.875,   0.875,   0.625,   0.5,  -0.375,  -0.625,  -0.375,
   0.5,   0.375,   1.625,   0.125,   0.25,   0.125,  -0.125,   0.25,
   0.375,   0.625,   1,   0.5,  -0.625,  -0.75,  -1,  -1.375,
  -0.5,  0.0,  -0.625,  -0.125,  -0.875,  -1.5,  -1,  -2,
  -0.75,  -0.75,  0.0,   0.25,  -1.125,  -1.125,  -1.375,  -0.375,
  -1.125,   0.25,   0.375,  -0.125,  -0.625,  -1.625,   0.5,  -2.5,
]

mg_queen_table = [
  -3.5,  0.0,   3.625,   1.5,   7.375,   5.5,   5.375,   5.625,
  -3,  -4.875,  -0.625,   0.125,  -2,   7.125,   3.5,   6.75,
  -1.625,  -2.125,   0.875,   1,   3.625,   7,   5.875,   7.125,
  -3.375,  -3.375,  -2,  -2,  -0.125,   2.125,  -0.25,   0.125,
  -1.125,  -3.25,  -1.125,  -1.25,  -0.25,  -0.5,   0.375,  -0.375,
  -1.75,   0.25,  -1.375,  -0.25,  -0.625,   0.25,   1.75,   0.625,
  -4.375,  -1,   1.375,   0.25,   1,   1.875,  -0.375,   0.125,
  -0.125,  -2.25,  -1.125,   1.25,  -1.875,  -3.125,  -3.875,  -6.25,
]

eg_queen_table = [
  -1.125,   2.75,   2.75,   3.375,   3.375,   2.375,   1.25,   2.5,
  -2.125,   2.5,   4,   5.125,   7.25,   3.125,   3.75,  0.0,
  -2.5,   0.75,   1.125,   6.125,   5.875,   4.375,   2.375,   1.125,
   0.375,   2.75,   3,   5.625,   7.125,   5,   7.125,   4.5,
  -2.25,   3.5,   2.375,   5.875,   3.875,   4.25,   4.875,   2.875,
  -2,  -3.375,   1.875,   0.75,   1.125,   2.125,   1.25,   0.625,
  -2.75,  -2.875,  -3.75,  -2,  -2,  -2.875,  -4.5,  -4,
  -4.125,  -3.5,  -2.75,  -5.375,  -0.625,  -4,  -2.5,  -5.125,
]

mg_king_table = [
  -8.125,   2.875,   2,  -1.875,  -7,  -4.25,   0.25,   1.625,
   3.625,  -0.125,  -2.5,  -0.875,  -1,  -0.5,  -4.75,  -3.625,
  -1.125,   3,   0.25,  -2,  -2.5,   0.75,   2.75,  -2.75,
  -2.125,  -2.5,  -1.5,  -3.375,  -3.75,  -3.125,  -1.75,  -4.5,
  -6.125,  -0.125,  -3.375,  -4.875,  -5.75,  -5.5,  -4.125,  -6.375,
  -1.75,  -1.75,  -2.75,  -5.75,  -5.5,  -3.75,  -1.875,  -3.375,
   0.125,   0.875,  -1,  -8,  -5.375,  -2,   1.125,   1,
  -1.875,   4.5,   1.5,  -6.75,   1,  -3.5,   3,   1.75,
]

eg_king_table = [
  -9.25,  -4.375,  -2.25,  -2.25,  -1.375,   1.875,   0.5,  -2.125,
  -1.5,   2.125,   1.75,   2.125,   2.125,   4.75,   2.875,   1.375,
   1.25,   2.125,   2.875,   1.875,   2.5,   5.625,   5.5,   1.625,
  -1,   2.75,   3,   3.375,   3.25,   4.125,   3.25,   0.375,
  -2.25,  -0.5,   2.625,   3,   3.375,   2.875,   1.125,  -1.375,
  -2.375,  -0.375,   1.375,   2.625,   2.875,   2,   0.875,  -1.125,
  -3.375,  -1.375,   0.5,   1.625,   1.75,   0.5,  -0.625,  -2.125,
  -6.625,  -4.25,  -2.625,  -1.375,  -3.5,  -1.75,  -3,  -5.375,
]

# quick reference to all piece square tables
MG_TABLES = {
    chess.PAWN: mg_pawn_table,
    chess.KNIGHT: mg_knight_table,
    chess.BISHOP: mg_bishop_table,
    chess.ROOK: mg_rook_table,
    chess.QUEEN: mg_queen_table,
    chess.KING: mg_king_table
}

EG_TABLES = {
    chess.PAWN: eg_pawn_table,
    chess.KNIGHT: eg_knight_table,
    chess.BISHOP: eg_bishop_table,
    chess.ROOK: eg_rook_table,
    chess.QUEEN: eg_queen_table,
    chess.KING: eg_king_table
}

# these are used to work out the phase of the game, how close is it to an endgame by calculating the material on the board
PHASE_WEIGHTS = {
    chess.PAWN: 1,
    chess.KNIGHT: 2,
    chess.BISHOP: 2,
    chess.ROOK: 3,
    chess.QUEEN: 6
}

MAX_PHASE = (
    2 * PHASE_WEIGHTS[chess.KNIGHT] +
    2 * PHASE_WEIGHTS[chess.BISHOP] +
    2 * PHASE_WEIGHTS[chess.ROOK] +
    1 * PHASE_WEIGHTS[chess.QUEEN] +
    8 * PHASE_WEIGHTS[chess.PAWN]
)

PIECE_VALUES = {
        chess.PAWN: 100,
        chess.KNIGHT: 320,
        chess.BISHOP: 330,
        chess.ROOK: 500,
        chess.QUEEN: 900,
        chess.KING: 0
    }


# maximum noise values for each AI difficulty
noise_factor = {'400 ELO': 0.28, '600 ELO': 0.24, '800 ELO': 0.2, '1200 ELO': 0.14, '1600 ELO': 0.09, '2000 ELO': 0}
# --------------------------------------------------------------------------------------------------------------

# CLASSES ------------------------------------------------------------------------------------------------------
# each square starts empty, the update_board function is then called which updates the GUI to match the board object
class BoardSquare:
    def __init__(self, colour, row, column):
        self.state = 'empty'
        self.is_target = False
        self.colour = colour
        self.row = row
        self.column = column

        # decides the actual colour of the square based on whether its a light (W) or a dark (B) square
        if self.colour == "W":
            square_colour = "#d2d8e0"
        else:
            square_colour = "#124482"

        self.square_widget = tk.Button(board_frame, bg=square_colour, bd=0, activebackground=square_colour, width=1, height=1, relief='ridge', command=self.square_clicked)
        self.square_widget.grid(row=row, column=column, sticky="nsew")

    # this is called when the button belonging to this class instance is clicked
    def square_clicked(self):
        global last_clicked_square

        # do nothing if the player should not be able to move pieces
        if not controller.player_can_move:
            return

        if self.is_target:
            for row in board_squares:
                for square in row:
                    if square.is_target:
                        square.set_is_target(False)

            # gets the two squares that the move involves
            from_square = row_col_to_square(last_clicked_square.row, last_clicked_square.column)
            to_square = row_col_to_square(self.row, self.column)

            # check if promotion is needed by checking if the move involves a pawn moving to the top or bottom row
            piece = board.piece_at(from_square)
            promotion = None
            if piece.piece_type == chess.PAWN:
                if (piece.color == chess.WHITE and chess.square_rank(to_square) == 7) or (piece.color == chess.BLACK and chess.square_rank(to_square) == 0):
                    # get the piece that the user chose to promote to
                    chosen_piece = pvp_white_promotion_piece.get() if piece.color == chess.WHITE else pvp_black_promotion_piece.get()
                    # map string to chess piece type
                    promotion_map = {"queen": chess.QUEEN, "bishop": chess.BISHOP, "knight": chess.KNIGHT, "rook": chess.ROOK}
                    promotion = promotion_map[chosen_piece]

            # includes the piece to which the user will promote to if the move is a promotion move
            if promotion:
                    move = chess.Move(from_square, to_square, promotion=promotion)
            else:
                move = chess.Move(from_square, to_square)

            # only plays the move if it was legal
            if move in board.legal_moves:
                board.push(move)

                set_black_vote_draw(False)
                set_white_vote_draw(False)

                update_board_gui()
                board_frame.update_idletasks()

                # only lets the user move their side's pieces in player vs ai mode
                if controller.menu == 'pvai':
                    controller.player_can_move = not controller.player_can_move

                    if (controller.menu == 'pvai'and not controller.player_can_move and not board.is_game_over()):
                        make_ai_move()

                    update_board_gui()
                elif controller.menu == 'puzzle':
                    puzzles[current_puzzle].puzzle_move_made(from_square, to_square)
                    last_clicked_square = self
                    update_board_gui()
                    # this prevents non-puzzle end of game messages from appearing
                    return
                
            # checks for all possible endings after the move
            if board.is_repetition():
                load_end_game_screen('Draw by repetition')
            elif board.is_insufficient_material():
                load_end_game_screen('Draw by insufficient material')
            elif board.is_stalemate():
                load_end_game_screen('Draw by stalemate')
            elif board.can_claim_fifty_moves():
                load_end_game_screen('Draw by 50 move rule')
            elif board.is_checkmate():
                # give the user a moment to see the checkmate. This is not useful for the other endings so is only here
                time.sleep(1.5)
                # winner is the one whose turn it currently isn't, because the previous move has already been played
                if board.turn == chess.WHITE:
                    winner = "Black"
                else:
                    winner = "White"

                load_end_game_screen(f"{winner} wins by checkmate")

        elif self.state == 'empty':
            for row in board_squares:
                for square in row:
                    if square.is_target:
                        square.set_is_target(False)

        else:
            for row in board_squares:
                for square in row:
                    if square.is_target:
                        square.set_is_target(False)

            from_square = row_col_to_square(self.row, self.column)

            # get legal moves from this square
            legal_moves_from_square = [move for move in board.legal_moves if move.from_square == from_square]

            # highlight target squares
            for move in legal_moves_from_square:
                to_square = move.to_square
                # convert back to row/column
                target_row = 7 - chess.square_rank(to_square)
                target_col = chess.square_file(to_square)

                target_square = board_squares[target_row][target_col]

                target_square.set_is_target(True)

        last_clicked_square = self

    # STATES
    # empty
    # all other states have a black / white version e.g. black_pawn
    # pawn, knight, bishop, rook, queen, king
    def set_state(self, new_state):
        self.state = new_state

        # updates image for the square, the index is chosen so that the correct image, the light or dark square version, is chosen
        square_index = 0 if self.colour == "W" else 1
        
        if new_state == 'empty':
            self.square_widget.config(image="")
            self.square_widget.original_img = None
            self.square_widget.current_img = None
            self.square_widget.unbind("<Configure>")
        else:
            img = piece_images[new_state][square_index]
            self.square_widget.original_img = img
            bind_resize(self.square_widget, img)

    def set_is_target(self, new_is_target):
        self.is_target = new_is_target

        if new_is_target:
            self.square_widget.config(bd=12)
        else:
            self.square_widget.config(bd=0)

class GameController:
    def __init__(self):
        # this is either 'main', 'pvai', 'pvp', or 'puzzle' representing each gamemode
        self.menu = 'main'
        # prevents the player moving when they shouldn't in pvai and puzzle modes
        self.player_can_move = True

# each puzzle will have its own instance of this class
class PuzzleController:
    def __init__(self, fen, correct_moves):
        # codes for the starting position and correct moves for a given puzzle respectively
        self.fen = fen
        self.correct_moves = correct_moves
        # counts how many moves have been made so that the correct move from correct_moves is accessed
        self.move_number = 0

    def puzzle_move_made(self, from_square, to_square):

        user_move = chess.Move(from_square, to_square)

        # if the user's move equals their best move and the puzzle hasn't finished, the other sides makes their best move
        if user_move == chess.Move.from_uci(self.correct_moves[self.move_number]):
            # this is the condition that the user still has moves to make before completing the puzzle
            if self.move_number + 1 < len(self.correct_moves):
                self.move_number += 1
                # this is the move automatically made by the other side
                next_move = chess.Move.from_uci(self.correct_moves[self.move_number])
                board.push(next_move)
                update_board_gui()
                self.move_number += 1
            # this runs if the user has made all their moves for the puzzle, therefore the puzzle has been completed
            else:
                load_end_game_screen('Puzzle Complete!') 

        # this is the case where the user made the wrong move
        else:
            controller.player_can_move = False
            puzzle_retry_button.place(relx=0.7, rely=0.55, relwidth=0.23, relheight=0.12)

# --------------------------------------------------------------------------------------------------------------

# PROGRAM OBJECTS ----------------------------------------------------------------------------------------------
window = tk.Tk()
SCREENWIDTH = window.winfo_screenwidth()
SCREENHEIGHT = window.winfo_screenheight()

# handles chessboard GUI
board_frame = tk.Frame(window, background='white')

# ensures the boardframe row and columns take up all available space
for i in range(8):
    board_frame.rowconfigure(i, weight=1, minsize=50)
    board_frame.columnconfigure(i, weight=1, minsize=50)

# handles chessboard game logic
board = chess.Board()

# handles turn logic
controller = GameController()

# killer moves are moves that caused alpha beta pruning to happen, these are good moves that could be considered for the AI's next turn before other moves
killer_moves = {}  # Dictionary to store killer moves by depth
history_table = [[0 for _ in range(64)] for _ in range(64)]

# stores the object instance of the last clicked square, this is used to make moves once the next square has been clicked to choose the destination
last_clicked_square = None
# the puzzle the user is playing, stored as 0 to 7
current_puzzle = 0

# creates an instance of the BoardSquare class for each square on the board and stores it in the 2D list board_squares
# is_white is a boolean that alternates after each loop so that each square is its correct colour
board_squares = []
is_white = True
for row in range(8):
    board_squares.append([])
    for column in range(8):
        board_squares[row].append(BoardSquare('W' if is_white else 'B', row, column))
        is_white = not is_white
    is_white = not is_white

# stores puzzles as a list of PuzzleController objects, each has its own fen and list of best moves which alternates between white and black moves
puzzles = [PuzzleController('2kr4/2pr3p/6pq/1Q4R1/1P5P/P4P1R/4K3/8 w - - 0 1', ['b5a6', 'c8b8', 'g5b5']),
           PuzzleController('4r3/R6p/2bp2pk/2p5/1rP1N1P1/1P5P/2P5/4R2K w - - 0 1', ['g4g5', 'h6h5', 'a7h7']),
           PuzzleController('1r3k2/3Q3p/q1pNp2n/4Pp2/1P3P1N/p5B1/P5P1/7K b - - 0 1', ['a6f1', 'h1h2', 'h6g4', 'h2h3', 'f1h1', 'g3h2', 'h1h2']),
           PuzzleController('2r4k/ppq1r1p1/1b2p1RB/4NpQ1/5P2/P7/1P1RN1PP/7K b - - 0 1', ['c7c1', 'e2c1', 'c8c1', 'd2d1', 'c1d1']),
           PuzzleController('3r2k1/p2P2p1/1q3p1p/8/3Q1P2/1P4PP/8/3R2K1 b - - 0 1', ['d8d7', 'd4b6', 'd7d1', 'g1g2', 'a7b6']),
           PuzzleController('5rk1/1p1qbpp1/5n2/2Pp1b1p/rP1Bp3/P5P1/3NBP1P/R2QR1K1 w - - 0 1', ['c5c6', 'd7c6', 'b4b5', 'c6e6', 'd1a4']),
           PuzzleController('2r4k/ppq1r1p1/1b2p1RB/4NpQ1/3p1P2/P7/1P1RN1PP/7K b - - 0 1', ['c7c1', 'e2g1', 'c1g1', 'h1g1', 'd4d3', 'd2f2', 'c8c1']),
           PuzzleController('rn2rk2/pp3p1Q/8/3b4/3p3R/5qPp/PP3P2/2R3K1 w - - 0 1', ['h7h8', 'f8e7', 'h8e5', 'd5e6', 'e5c5', 'e7f6', 'h4h6', 'f6g7', 'c5g5', 'g7f8', 'h6h8'])]

# --------------------------------------------------------------------------------------------------------------

# IMAGES -------------------------------------------------------------------------------------------------------
playvsai_img_orig = Image.open("PlayVsAIButton.png")
twoplayer_img_orig = Image.open("TwoPlayerButton.png")
puzzles_img_orig = Image.open("PuzzlesButton.png")
back_img_orig = Image.open("BackButton.png")

# dictionary for all piece images, the board square's state determines which key to use and then the relevant of the two images is chosen from the list
# depending on if it is a light or dark square
# black and white targets look the same but are stored separately so that the game knows which side can actually use the target square
piece_images = {
    "white_pawn": [
        Image.open("lightWhitePawn.png"),
        Image.open("darkWhitePawn.png")
    ],
    "black_pawn": [
        Image.open("lightBlackPawn.png"),
        Image.open("darkBlackPawn.png")
    ],
    "white_knight": [
        Image.open("lightWhiteKnight.png"),
        Image.open("darkWhiteKnight.png")
    ],
    "black_knight": [
        Image.open("lightBlackKnight.png"),
        Image.open("darkBlackKnight.png")
    ],
    "white_bishop": [
        Image.open("lightWhiteBishop.png"),
        Image.open("darkWhiteBishop.png")
    ],
    "black_bishop": [
        Image.open("lightBlackBishop.png"),
        Image.open("darkBlackBishop.png")
    ],
    "white_rook": [
        Image.open("lightWhiteRook.png"),
        Image.open("darkWhiteRook.png")
    ],
    "black_rook": [
        Image.open("lightBlackRook.png"),
        Image.open("darkBlackRook.png")
    ],
    "white_queen": [
        Image.open("lightWhiteQueen.png"),
        Image.open("darkWhiteQueen.png")
    ],
    "black_queen": [
        Image.open("lightBlackQueen.png"),
        Image.open("darkBlackQueen.png")
    ],
    "white_king": [
        Image.open("lightWhiteKing.png"),
        Image.open("darkWhiteKing.png")
    ],
    "black_king": [
        Image.open("lightBlackKing.png"),
        Image.open("darkBlackKing.png")
    ]
}

# FUNCTIONS --------------------------------------------------------------------------------------------------------------

def bind_resize(button, original_img):
    button.unbind("<Configure>")
    button.original_img = original_img   # store permanently

    last_size = {"w": None, "h": None}

    def resize(event=None):
        w = button.winfo_width()
        h = button.winfo_height()

        if w < 20 or h < 20:
            return

        if last_size["w"] == w and last_size["h"] == h:
            return

        last_size["w"] = w
        last_size["h"] = h

        resized = button.original_img.resize((w, h), Image.Resampling.LANCZOS)
        tk_img = ImageTk.PhotoImage(resized)

        button.current_img = tk_img       # keep reference
        button.config(image=tk_img)

    button.bind("<Configure>", resize)
    button.after_idle(resize)

def load_pvp():
    controller.menu = 'pvp'
    pvp_frame.place(relx=0, rely=0, relwidth=1, relheight=1)
    board_frame.place(relx=0.05, rely=0.05, relwidth=0.58, relheight=0.9)
    back_button.place(relx=0, rely=0, relwidth=0.05, relheight=0.09)

    # ensures the chess board and back button appear above the background
    board_frame.lift()
    back_button.lift()

    main_menu.place_forget()

def load_pvai_setup():
    pvai_setup_frame.place(relx=0, rely=0, relwidth=1, relheight=1)
    back_button.place(relx=0, rely=0, relwidth=0.05, relheight=0.09)

    back_button.lift()

    main_menu.place_forget()

def load_pvai():
    controller.menu = 'pvai'
    pvai_frame.place(relx=0, rely=0, relwidth=1, relheight=1)
    board_frame.place(relx=0.05, rely=0.05, relwidth=0.58, relheight=0.9)
    back_button.place(relx=0, rely=0, relwidth=0.05, relheight=0.09)

    back_button.lift()
    board_frame.lift()

    main_menu.place_forget()

    # if the user selected black, they cannot move initially while the AI thinks until it is their turn
    if selected_pieces.get() == 'black':
        controller.player_can_move = False

        board_frame.update_idletasks()

        # AI makes first move
        make_ai_move()
        update_board_gui()
        board_frame.update_idletasks()

def load_puzzle_selection():
    puzzle_selection_frame.place(relx=0, rely=0, relwidth=1, relheight=1)
    back_button.place(relx=0, rely=0, relwidth=0.05, relheight=0.09)

    back_button.lift()

    main_menu.place_forget()
    puzzle_frame.place_forget()
    board_frame.place_forget()

def load_puzzle(puzzle_number):
    global current_puzzle
    current_puzzle = puzzle_number

    controller.menu = 'puzzle'
    puzzle_frame.place(relx=0, rely=0, relwidth=1, relheight=1)
    board_frame.place(relx=0.05, rely=0.05, relwidth=0.58, relheight=0.9)
    back_button.place(relx=0, rely=0, relwidth=0.05, relheight=0.09)

    back_button.lift()
    board_frame.lift()

    main_menu.place_forget()

    # set the fen of the puzzle
    puzzle_object = puzzles[puzzle_number]
    board.set_fen(puzzle_object.fen)

    user_puzzle_colour_label.config(text=('You play as White' if board.turn == chess.WHITE else 'You play as Black'))
    update_board_gui()

def load_main_menu():
    controller.menu = 'main'
    controller.player_can_move = True
    main_menu.place(relx=0, rely=0, relwidth=1, relheight=1)

    board_frame.place_forget()
    pvp_frame.place_forget()
    pvai_frame.place_forget()
    pvai_setup_frame.place_forget()
    puzzle_frame.place_forget()
    puzzle_selection_frame.place_forget()
    back_button.place_forget()
    end_game_frame.place_forget()

    reset_puzzle_numbers()
    puzzle_retry_button.place_forget()

    board.reset()
    for row in board_squares:
                for square in row:
                    if square.is_target:
                        square.set_is_target(False)

    update_board_gui()

# input - string that describes how the game ended, called when the game ends
def load_end_game_screen(message):

    end_game_frame.place(relx=0.04, rely=0.05, relwidth=0.92, relheight=0.9)
    end_game_message.config(text=message)

    end_game_frame.lift()

def hide_end_game_screen():

    reset_puzzle_numbers()
    puzzle_retry_button.place_forget()


    board.reset()

    # player_can_move ensures the user can only move when it is their turn, not the AI's
    if selected_pieces.get() == 'black' and controller.menu == 'pvai':
        controller.player_can_move = False
        # ensures the AI makes a move when the game restarts
        make_ai_move()
        controller.player_can_move = True
    else:
        controller.player_can_move = True

    update_board_gui()

    end_game_frame.place_forget()

    if controller.menu == 'puzzle':
        load_puzzle_selection()

# converts python chess piece representation to the format used by the BoardSquare state attribute
def piece_to_key(piece):
    if piece is None:
        return "empty"
    
    color = "white" if piece.color == chess.WHITE else "black"
    
    type_map = {
        chess.PAWN: "pawn",
        chess.KNIGHT: "knight",
        chess.BISHOP: "bishop",
        chess.ROOK: "rook",
        chess.QUEEN: "queen",
        chess.KING: "king"
    }
    
    piece_name = type_map[piece.piece_type]
    
    return f"{color}_{piece_name}"

def update_board_gui():
    # uses python chess board to update the board's GUI representation
    for row in range(8):
        for col in range(8):
            # Get square index in python-chess (0 = a8, 63 = h1)
            square_index = chess.square(col, 7 - row)  # chess.square(file, rank)
            piece = board.piece_at(square_index)
            
            # Convert piece to image key
            key = piece_to_key(piece)
            
            # Update the GUI
            board_squares[row][col].set_state(key)

def row_col_to_square(row, col):
    # python-chess numbering: A1=0, H1=7, A2=8, ..., H8=63
    return chess.square(col, 7-row)

def set_white_vote_draw(new_value):
    global white_vote_draw

    white_vote_draw = new_value

    if white_vote_draw and black_vote_draw:
        load_end_game_screen('Draw by agreement')

def set_black_vote_draw(new_value):
    global black_vote_draw

    black_vote_draw = new_value

    if white_vote_draw and black_vote_draw:
        load_end_game_screen('Draw by agreement')

def quiescence(position, alpha, beta, maximising_player):
    stand_pat = evaluate_board(position)

    if maximising_player:
        if stand_pat >= beta:
            return stand_pat
        alpha = max(alpha, stand_pat)

    else:
        if stand_pat <= alpha:
            return stand_pat
        beta = min(beta, stand_pat)

    in_check = position.is_check()

    # Generate only moves that quiescence will actually search
    if in_check:
        moves = list(position.legal_moves)
    else:
        moves = [move for move in position.legal_moves
                 if position.is_capture(move)]

    moves = order_moves(position, moves, 0)

    for move in moves:
        position.push(move)
        eval_score = quiescence(position, alpha, beta, not maximising_player)
        position.pop()

        if maximising_player:
            if eval_score >= beta:
                return eval_score
            alpha = max(alpha, eval_score)
        else:
            if eval_score <= alpha:
                return eval_score
            beta = min(beta, eval_score)

    return alpha if maximising_player else beta

def minimax(position, depth, alpha, beta, maximising_player, root=False):
    # first check if an end of game position has been reached
    if position.is_checkmate():
        # Side to move is checkmated, so they lose, depth favours earlier mates
        return (-1000 - depth, None) if maximising_player else (1000 + depth, None)

    # if the game finished and it wasn't a checkmate, it's a draw
    if position.is_game_over():
        return 0, None

    # recursion base case
    if depth == 0:
        return quiescence(position, alpha, beta, maximising_player), None

    best_move = None

    # while finding the best moves, the moves are made on the python chess board, but this is okay as the moves are then undone
    # and the GUI is not updated therefore this does not mess the UI up

    moves = list(position.legal_moves)
    moves = order_moves(position, moves, depth)

    # white is maximising player, finds white's best move
    if maximising_player:
        max_eval = -math.inf

        # checks all possible moves
        for move in moves:
            position.push(move)
            # recursive call
            eval_score, _ = minimax(position, depth - 1, alpha, beta, False)
            position.pop()

            if eval_score > max_eval:
                max_eval = eval_score
                best_move = move

            alpha = max(alpha, eval_score)
            if beta <= alpha:
                break  # beta cut-off

        return max_eval, best_move

    # finds black's best move
    else:
        min_eval = math.inf

        # checks all possible moves
        for move in moves:
            position.push(move)
            # recursive call
            eval_score, _ = minimax(position, depth - 1, alpha, beta, True)
            position.pop()

            if eval_score < min_eval:
                min_eval = eval_score
                best_move = move

            beta = min(beta, eval_score)
            if beta <= alpha:
                break  # alpha cut-off

        return min_eval, best_move
    
def evaluate_board(position):

    mg_score = 0
    eg_score = 0
    white_phase = 0
    black_phase = 0

    # counts material value for both sides, white positive, black negative
    for piece_type in [chess.PAWN, chess.KNIGHT, chess.BISHOP, chess.ROOK, chess.QUEEN, chess.KING]:
        value = PIECE_VALUES[piece_type]
        phase_weight = PHASE_WEIGHTS.get(piece_type, 0)
        
        # White pieces
        for square in position.pieces(piece_type, chess.WHITE):
            mg_score += value + psqt_value(piece_type, square, chess.WHITE, True)
            eg_score += value + psqt_value(piece_type, square, chess.WHITE, False)
            white_phase += phase_weight
        
        # Black pieces
        for square in position.pieces(piece_type, chess.BLACK):
            mg_score -= value + psqt_value(piece_type, square, chess.BLACK, True)
            eg_score -= value + psqt_value(piece_type, square, chess.BLACK, False)
            black_phase += phase_weight

    phase = min(white_phase, black_phase) / MAX_PHASE
    score = (mg_score * phase + eg_score * (1 - phase))
    return score / 1000

def make_ai_move():

    # ensures the board stays updated between the two moves (user and AI move)
    update_board_gui()

    ai_thinking_label.config(text='AI is thinking')
    board_frame.update_idletasks()

    # calculates a dynamic depth for minimax based on game phase
    search_depth = calculate_dynamic_depth()

    # calculate a value for each next move.
    legal_moves = list(board.legal_moves)
    scored_moves = []

    for move in legal_moves:
        board.push(move)
        # We search one level shallower here because we already pushed a move
        score, _ = minimax(board, search_depth - 1, -math.inf, math.inf, board.turn == chess.WHITE)
        board.pop()
        scored_moves.append((score, move))

    noisy_moves = []
    for score, move in scored_moves:
        # We apply noise to the score for different difficulties, use uniform if gaussian creates too many outliers
        noise = random.gauss(0, noise_factor[selected_difficulty.get()]) 
        noisy_moves.append((score + noise, move))

    # Pick the move that is best AFTER noise
    # If white is moving, we want the highest noisy score. If black, the lowest.
    if board.turn == chess.WHITE:
        best_move = max(noisy_moves, key=lambda x: x[0])[1]
    else:
        best_move = min(noisy_moves, key=lambda x: x[0])[1]

    if best_move is not None:
        board.push(best_move)

    # it is now the user's turn again
    controller.player_can_move = True
    ai_thinking_label.config(text='')

def calculate_dynamic_depth():
    # calculate game phase in order to work out an appropriate depth limit for minimax search
    phase = 0
    for piece_type in [chess.KNIGHT, chess.BISHOP, chess.ROOK, chess.QUEEN]:
        phase += len(board.pieces(piece_type, chess.WHITE)) * PIECE_VALUES[piece_type]
        phase += len(board.pieces(piece_type, chess.BLACK)) * PIECE_VALUES[piece_type]

    # converts to between 1 and 0, max phase is timesed by 2 as both sides are included here
    phase /= (MAX_PHASE * 2)

    '''if phase <= 0.25:
        search_depth = DEPTH_LIMIT + 3
    elif phase <= 0.3:
        search_depth = DEPTH_LIMIT + 2
    elif phase <= 0.4:
        search_depth = DEPTH_LIMIT + 1
    else:
        search_depth = DEPTH_LIMIT'''
    
    if phase <= 0.25:
        search_depth = DEPTH_LIMIT + 4
    elif phase <= 0.3:
        search_depth = DEPTH_LIMIT + 3
    elif phase <= 0.4:
        search_depth = DEPTH_LIMIT + 2
    elif phase <= 0.6:
        search_depth = DEPTH_LIMIT + 1
    else:
        search_depth = DEPTH_LIMIT

    return search_depth

# gets piece square table value
@functools.lru_cache(maxsize=1024)
def psqt_value(piece_type, square, color, mg=True):
    table = MG_TABLES[piece_type] if mg else EG_TABLES[piece_type]
    index = square if color == chess.BLACK else chess.square_mirror(square)
    return table[index]

# Takes a list of moves as input and returns the same moves but ordered from best to worst based on a heuristic
def order_moves(position, moves, depth):
    ordered = []

    for move in moves:
        score = 0

        # Captures (MVV-LVA - Most Valuable Victim, Least Valuable Attacker)
        if position.is_capture(move):
            victim = position.piece_at(move.to_square)
            if victim is None:  # en passant
                victim = chess.Piece(chess.PAWN, not position.turn)

            attacker = position.piece_at(move.from_square)

            score += 10000 + (
                10 * PIECE_VALUES[victim.piece_type]
                - PIECE_VALUES[attacker.piece_type]
            )

        ordered.append((score, move))

    ordered.sort(key=lambda x: x[0], reverse=True)

    return [m for _, m in ordered]

def reset_puzzle_numbers():
    for i in puzzles:
        i.move_number = 0

def puzzle_retry_move():
    # undoes the last played move
    board.pop()
    update_board_gui()
    puzzle_retry_button.place_forget()
    controller.player_can_move = True

# --------------------------------------------------------------------------------------------------------------
# initial window configuration
window.geometry(f'{SCREENWIDTH}x{SCREENHEIGHT}')
window.config(bg=BG_COLOUR)

update_board_gui()

back_button = tk.Button(window, borderwidth=0, highlightthickness=0, cursor="hand2", bg=BG_COLOUR, relief='sunken', command=load_main_menu)

bind_resize(back_button, back_img_orig)

# MAIN MENU ----------------------------------------------------------------------------------------------------
main_menu = tk.Frame(window, bg=BG_COLOUR)

tk.Label(main_menu, bg=BG_COLOUR, fg='white', text='Chess Go', font=TITLE_SIZE).place(relx=0, rely=0, relwidth=1, relheight=0.15)
tk.Label(main_menu, bg=BG_COLOUR, fg='white', text='© Ondrej Vamos 2026', font=INFO_SIZE).place(relx=0, rely=0.9, relwidth=1, relheight=0.1)

btn_playvsai = tk.Button(main_menu, borderwidth=0, highlightthickness=0, cursor="hand2", bg=BG_COLOUR, relief='sunken', command=load_pvai_setup)
btn_playvsai.place(relx=0.075, rely=0.2, relwidth=0.25, relheight=0.68)

btn_twoplayer = tk.Button(main_menu, borderwidth=0, highlightthickness=0, cursor="hand2", bg=BG_COLOUR, relief='sunken', command=load_pvp)
btn_twoplayer.place(relx=0.375, rely=0.2, relwidth=0.25, relheight=0.68)

btn_puzzles = tk.Button(main_menu, borderwidth=0, highlightthickness=0, cursor="hand2", bg=BG_COLOUR, relief='sunken', command=load_puzzle_selection)
btn_puzzles.place(relx=0.675, rely=0.2, relwidth=0.25, relheight=0.68)

main_menu.place(relx=0, rely=0, relwidth=1, relheight=1)

# resizes image size when window size changes
bind_resize(btn_playvsai, playvsai_img_orig)
bind_resize(btn_twoplayer, twoplayer_img_orig)
bind_resize(btn_puzzles, puzzles_img_orig)
# --------------------------------------------------------------------------------------------------------------

# PLAYER VS PLAYER GUI -----------------------------------------------------------------------------------------

pvp_frame = tk.Frame(window, background=BG_COLOUR)

# the piece that white pawns will promote to
pvp_white_promotion_piece = tk.StringVar()
pvp_white_promotion_piece_options = ['queen', 'bishop', 'knight', 'rook']
pvp_white_promotion_piece.set('queen')

# both need to be true to trigger a draw by agreement
white_vote_draw = False
black_vote_draw = False

tk.Button(pvp_frame, bg=BUTTON_COLOUR, fg='white', font=INFO_SIZE, text='White Vote Draw', bd=0, command=lambda: set_white_vote_draw(True)).place(relx=0.68, rely=0.83, relwidth=0.12, relheight=0.08)
tk.Button(pvp_frame, bg=BUTTON_COLOUR, fg='white', font=INFO_SIZE, text='White Resign', bd=0, command=lambda:load_end_game_screen('Black wins by resignation')).place(relx=0.83, rely=0.83, relwidth=0.12, relheight=0.08)

tk.Label(pvp_frame, background=BG_COLOUR, fg='white', font=INFO_SIZE, text='White pawns promote to:').place(relx=0.68, rely=0.57, relwidth=0.27, relheight=0.08)
tk.OptionMenu(pvp_frame, pvp_white_promotion_piece, *pvp_white_promotion_piece_options).place(relx=0.72, rely=0.65, relwidth=0.19, relheight=0.1)

# the piece that black pawns will promote to
pvp_black_promotion_piece = tk.StringVar()
pvp_black_promotion_piece_options = ['queen', 'bishop', 'knight', 'rook']
pvp_black_promotion_piece.set('queen')

tk.Button(pvp_frame, bg=BUTTON_COLOUR, fg='white', font=INFO_SIZE, text='Black Vote Draw', bd=0, command=lambda: set_black_vote_draw(True)).place(relx=0.68, rely=0.38, relwidth=0.12, relheight=0.08)
tk.Button(pvp_frame, bg=BUTTON_COLOUR, fg='white', font=INFO_SIZE, text='Black Resign', bd=0, command=lambda:load_end_game_screen('White wins by resignation')).place(relx=0.83, rely=0.38, relwidth=0.12, relheight=0.08)

tk.Label(pvp_frame, background=BG_COLOUR, fg='white', font=INFO_SIZE, text='Black pawns promote to:').place(relx=0.68, rely=0.12, relwidth=0.27, relheight=0.08)
tk.OptionMenu(pvp_frame, pvp_black_promotion_piece, *pvp_black_promotion_piece_options).place(relx=0.72, rely=0.2, relwidth=0.19, relheight=0.1)

# --------------------------------------------------------------------------------------------------------------

# PLAYER VS AI SETUP GUI ---------------------------------------------------------------------------------------------

pvai_setup_frame = tk.Frame(window, background=BG_COLOUR)

tk.Label(pvai_setup_frame, bg=LABEL_COLOUR).place(relx=0.25, rely=0.15, relwidth=0.5, relheight=0.75)
tk.Button(pvai_setup_frame, bg=BUTTON_COLOUR, text='Confirm', fg='white', font=SUBHEADING_SIZE,
           borderwidth=0, highlightthickness=0, cursor="hand2", relief='sunken', command=load_pvai).place(relx=0.375, rely=0.75, relwidth=0.25, relheight=0.1)
tk.Label(pvai_setup_frame, bg=LABEL_COLOUR, text='AI Difficulty', font=SUBHEADING_SIZE, fg='white').place(relx=0.25, rely=0.3, relwidth=0.25, relheight=0.1)
tk.Label(pvai_setup_frame, bg=LABEL_COLOUR, text='Your Pieces', font=SUBHEADING_SIZE, fg='white').place(relx=0.25, rely=0.5, relwidth=0.25, relheight=0.1)

# settings widgets and variables
selected_difficulty = tk.StringVar()
selected_difficulty.set('2000 ELO')

selected_pieces = tk.StringVar()
selected_pieces.set('white')

pieces_options = ['white', 'black']
difficulty_options = ['400 ELO', '600 ELO', '800 ELO', '1200 ELO', '1600 ELO', '2000 ELO']

tk.OptionMenu(pvai_setup_frame, selected_difficulty, *difficulty_options).place(relx=0.5, rely=0.3, relwidth=0.2, relheight=0.1)
tk.OptionMenu(pvai_setup_frame, selected_pieces, *pieces_options).place(relx=0.5, rely=0.5, relwidth=0.2, relheight=0.1)


# --------------------------------------------------------------------------------------------------------------

# PLAYER VS AI GUI ---------------------------------------------------------------------------------------------

pvai_frame = tk.Frame(window, background=BG_COLOUR)

# tracks the piece that pawns will promote to for the player
pvai_promotion_piece = tk.StringVar()
pvai_promotion_piece_options = ['queen', 'bishop', 'knight', 'rook']
pvai_promotion_piece.set('queen')

tk.Button(pvai_frame, bg=BUTTON_COLOUR, fg='white', font=SUBHEADING_SIZE, text='Resign', bd=0, command=lambda: load_end_game_screen(f'{'Black' if selected_pieces.get() == 'white' else 'White'} wins by resignation')).place(relx=0.72, rely=0.68, relwidth=0.19, relheight=0.08)

tk.Label(pvai_frame, background=BG_COLOUR, fg='white', font=SUBHEADING_SIZE, text='Your pawns promote to:').place(relx=0.68, rely=0.42, relwidth=0.27, relheight=0.08)
tk.OptionMenu(pvai_frame, pvai_promotion_piece, *pvai_promotion_piece_options).place(relx=0.72, rely=0.5, relwidth=0.19, relheight=0.1)

# label to show when the AI is thinking
ai_thinking_label = tk.Label(pvai_frame, background=BG_COLOUR, fg='white', font=TITLE_SIZE)
ai_thinking_label.place(relx=0.62, rely=0.2, relwidth=0.39, relheight=0.15)

# --------------------------------------------------------------------------------------------------------------

# PUZZLE SELECTION GUI -----------------------------------------------------------------------------------------

puzzle_selection_frame = tk.Frame(window, background=BG_COLOUR)

tk.Label(puzzle_selection_frame, bg=LABEL_COLOUR).place(relx=0.05, rely=0.1, relwidth=0.9, relheight=0.8)
tk.Label(puzzle_selection_frame, bg=LABEL_COLOUR, text='Select a Puzzle', font=TITLE_SIZE, fg='white').place(relx=0.05, rely=0.1, relwidth=0.9, relheight=0.15)

tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='1', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(0)).place(relx=0.14, rely=0.3, relwidth=0.15, relheight=0.2)
tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='2', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(1)).place(relx=0.33, rely=0.3, relwidth=0.15, relheight=0.2)
tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='3', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(2)).place(relx=0.52, rely=0.3, relwidth=0.15, relheight=0.2)
tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='4', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(3)).place(relx=0.71, rely=0.3, relwidth=0.15, relheight=0.2)
tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='5', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(4)).place(relx=0.14, rely=0.6, relwidth=0.15, relheight=0.2)
tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='6', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(5)).place(relx=0.33, rely=0.6, relwidth=0.15, relheight=0.2)
tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='7', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(6)).place(relx=0.52, rely=0.6, relwidth=0.15, relheight=0.2)
tk.Button(puzzle_selection_frame, bg=BUTTON_COLOUR, text='8', font=TITLE_SIZE, fg='white', command=lambda: load_puzzle(7)).place(relx=0.71, rely=0.6, relwidth=0.15, relheight=0.2)

# --------------------------------------------------------------------------------------------------------------

# PUZZLE GUI -----------------------------------------------------------------------------------------

puzzle_frame = tk.Frame(window, background=BG_COLOUR)

puzzle_retry_button = tk.Button(puzzle_frame, bg=BUTTON_COLOUR, fg='white', font=SUBHEADING_SIZE, text='Retry', bd=0, command=puzzle_retry_move)

# shows which pieces the user controls. This does not need to update during the puzzle so is just set once when the puzzle is loaded.
user_puzzle_colour_label = tk.Label(puzzle_frame, bg=BG_COLOUR, fg='white', font=HEADING_SIZE)
user_puzzle_colour_label.place(relx=0.63, rely=0.35, relwidth=0.37, relheight=0.15)

# --------------------------------------------------------------------------------------------------------------

# END OF GAME GUI ----------------------------------------------------------------------------------------------

end_game_frame = tk.Frame(window, background=LABEL_COLOUR)

end_game_message = tk.Label(end_game_frame, background=LABEL_COLOUR, fg='white', font=TITLE_SIZE)
end_game_message.place(relx=0, rely=0.15, relwidth=1, relheight=0.3)

tk.Button(end_game_frame, text='New Game', fg='white', font=SUBHEADING_SIZE, background=BUTTON_COLOUR, command=hide_end_game_screen).place(relx=0.1, rely=0.7, relwidth=0.35, relheight=0.15)
tk.Button(end_game_frame, text='Main Menu', fg='white', font=SUBHEADING_SIZE, background=BUTTON_COLOUR, command=load_main_menu).place(relx=0.55, rely=0.7, relwidth=0.35, relheight=0.15)

# --------------------------------------------------------------------------------------------------------------

print(board)
window.mainloop()